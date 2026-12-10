/-
  WCTLean/Dimension.lean

  Integer-exponent dimension algebra (M, L, T).
-/

namespace WCTLean

/-- A physical dimension as a triple of integer exponents
    `(m, l, t)` meaning `M^m · L^l · T^t`. -/
structure Dim where
  m : Int
  l : Int
  t : Int
  deriving DecidableEq, Repr

namespace Dim

/-- Dimensionless quantity. -/
def one : Dim := ⟨0, 0, 0⟩

/-- Product of two dimensions: exponents add. -/
def mul (a b : Dim) : Dim := ⟨a.m + b.m, a.l + b.l, a.t + b.t⟩

/-- Inverse of a dimension: exponents negate. -/
def inv (a : Dim) : Dim := ⟨-a.m, -a.l, -a.t⟩

/-- Quotient of two dimensions: exponents subtract. -/
def div (a b : Dim) : Dim := ⟨a.m - b.m, a.l - b.l, a.t - b.t⟩

/-- Integer power of a dimension. -/
def pow (a : Dim) (n : Int) : Dim := ⟨a.m * n, a.l * n, a.t * n⟩

instance : Mul Dim := ⟨mul⟩
instance : Div Dim := ⟨div⟩
instance : Inv Dim := ⟨inv⟩
instance : One Dim := ⟨one⟩

@[simp] theorem mul_def (a b : Dim) :
    a * b = ⟨a.m + b.m, a.l + b.l, a.t + b.t⟩ := rfl

@[simp] theorem div_def (a b : Dim) :
    a / b = ⟨a.m - b.m, a.l - b.l, a.t - b.t⟩ := rfl

@[simp] theorem inv_def (a : Dim) :
    a⁻¹ = ⟨-a.m, -a.l, -a.t⟩ := rfl

end Dim

/-! ### Required constants -/

/-- Mass dimension `M`. -/
def massDim : Dim := ⟨1, 0, 0⟩

/-- Length dimension `L`. -/
def lengthDim : Dim := ⟨0, 1, 0⟩

/-- Time dimension `T`. -/
def timeDim : Dim := ⟨0, 0, 1⟩

/-- Velocity dimension `L · T⁻¹`. -/
def velocityDim : Dim := ⟨0, 1, -1⟩

/-- Action dimension `M · L² · T⁻¹` (e.g. ℏ). -/
def actionDim : Dim := ⟨1, 2, -1⟩

/-- Inverse length dimension `L⁻¹` (e.g. wavenumber). -/
def inverseLengthDim : Dim := ⟨0, -1, 0⟩

/-! ### Convenience wrappers -/

/-- Dimension multiplication. -/
def mulDim (a b : Dim) : Dim := Dim.mul a b

/-- Dimension division. -/
def divDim (a b : Dim) : Dim := Dim.div a b

/-- Dimension inverse. -/
def invDim (a : Dim) : Dim := Dim.inv a

/-! ### The headline lemma -/

/-- `[ℏ / c · k] = M`.

    `(1,2,-1) - (0,1,-1) + (0,-1,0) = (1,0,0)` -/
theorem hbar_div_c_mul_k_is_mass :
    mulDim (divDim actionDim velocityDim) inverseLengthDim = massDim := by
  decide

/-! ### Weighted-average dimension preservation

A dimension-tagged scalar carries an opaque numeric value together with
its declared dimension. Addition and scalar multiplication preserve the
dimension tag, so any finite weighted average of like-dimensioned
quantities carries the same dimension tag. -/

/-- An opaque scalar carrying a declared dimension. -/
structure Tagged where
  value : Float
  dim   : Dim

namespace Tagged

/-- Add two tagged quantities of the same dimension. -/
def addSame (a b : Tagged) (h : a.dim = b.dim) : Tagged :=
  ⟨a.value + b.value, a.dim⟩

/-- Multiply a tagged quantity by a dimensionless scalar weight. -/
def smulDimensionless (w : Float) (a : Tagged) : Tagged :=
  ⟨w * a.value, a.dim⟩

@[simp] theorem addSame_dim (a b : Tagged) (h : a.dim = b.dim) :
    (addSame a b h).dim = a.dim := rfl

@[simp] theorem smul_dim (w : Float) (a : Tagged) :
    (smulDimensionless w a).dim = a.dim := rfl

end Tagged

/-- Check every input dimension before aggregating values. -/
def allSameDim (d : Dim) : List Tagged → Bool
  | [] => true
  | x :: xs => decide (x.dim = d) && allSameDim d xs

theorem allSameDim_of (d : Dim) (xs : List Tagged)
    (h : ∀ x ∈ xs, x.dim = d) : allSameDim d xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : a.dim = d := h a (by simp)
    have ht : ∀ x ∈ xs, x.dim = d := fun x hx => h x (by simp [hx])
    simp [allSameDim, ha, ih ht]

/-- Aggregate the zipped weights only when every input has the declared
dimension. Mixed or incorrectly tagged inputs are explicitly rejected. -/
def weightedSum (d : Dim) (xs : List Tagged) (ws : List Float) : Option Tagged :=
  if allSameDim d xs then
    let pairs := xs.zip ws
    let v := pairs.foldl (fun acc (xw : Tagged × Float) => acc + xw.2 * xw.1.value) 0.0
    some ⟨v, d⟩
  else none

/-- Every accepted result has the validated dimension. -/
theorem weightedSum_dim (d : Dim) (xs : List Tagged) (ws : List Float) (out : Tagged)
    (h : weightedSum d xs ws = some out) : out.dim = d := by
  by_cases hc : allSameDim d xs = true
  · simp [weightedSum, hc] at h
    cases h
    rfl
  · simp [weightedSum, hc] at h

/-- A weighted average of inverse-length quantities succeeds and
the resulting dimension is inverse length. -/
theorem weighted_average_preserves_dimension
    (xs : List Tagged) (ws : List Float)
    (h : ∀ x ∈ xs, x.dim = inverseLengthDim) :
    ∃ out, weightedSum inverseLengthDim xs ws = some out ∧ out.dim = inverseLengthDim := by
  have hc := allSameDim_of inverseLengthDim xs h
  unfold weightedSum
  rw [if_pos hc]
  exact ⟨_, rfl, rfl⟩

/-- Regression: the old unchecked implementation silently relabelled mass
as inverse length. The checked implementation must reject that input. -/
theorem weightedSum_rejects_wrong_dimension :
    weightedSum inverseLengthDim [⟨0.0, massDim⟩] [1.0] = none := by
  rfl

end WCTLean
