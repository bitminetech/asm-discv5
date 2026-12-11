import Proofs.Discv5NodeAddRISCV64ScalarResult
import Proofs.Discv5SetEndpointRISCV64SitePeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe)
open Discv5.SetEndpoint.RISCV64 (decodeGPR ScalarRead ScalarWrite JumpAligned aligned_add)

def WordEventAligned (e : Access) : Prop :=
  (∀ a, e.read = some (a,8) → a.toNat % 8 = 0) ∧
  (∀ a, e.write = some (a,8) → a.toNat % 8 = 0)

def dataBase : instruction → Option regidx
  | .LOAD (_,src,_,_,_) | .STORE (_,_,src,_) => some src
  | _ => none

def branchOffset : instruction → Address
  | .BTYPE (imm,_,_,_) => imm.signExtend 64
  | .JAL (imm,_) => imm.signExtend 64
  | _ => 0

theorem jump_aligned (pc : Address) (instruction : instruction) (even : pc.toNat % 2 = 0)
    (offset : (branchOffset instruction).toNat % 2 = 0) : JumpAligned pc instruction := by
  cases instruction <;> try trivial
  case JAL args =>
    exact halfword_aligned_of_toNat _ (aligned_add (by decide) even offset)
  case BTYPE args =>
    exact halfword_aligned_of_toNat _ (aligned_add (by decide) even offset)

def addressFrom (readRegister : regidx → Address) : instruction → Address
  | .LOAD (imm,src,_,_,_) | .STORE (imm,_,src,_) => readRegister src + imm.signExtend 64
  | _ => 0

theorem observed_loans {p : Placement} {initial s : Machine} {base pc : Address}
    {site : Site} {readRegister : regidx → Address} {address : Address}
    (observedAddress : dataBase site.scalar ≠ none → address = addressFrom readRegister site.scalar)
    (same : ∀ src, dataBase site.scalar = some src → ∀ v, decodeGPR s src = some v → readRegister src = v)
    (granted : EventGranted p initial base (observe pc site address))
    (aligned : WordEventAligned (observe pc site address))
    (jump : JumpAligned pc site.scalar) :
    ScalarLoans p initial s pc site.scalar := by
  have reads (a : Address) (w : Nat) (seen : ScalarRead s site.scalar = some (a,w)) :
      (observe pc site address).read = some (a,w) := by
    change (match site.scalar with | .LOAD (_,_,_,_,width) => some (address,width.toNat) | _ => none) = _
    generalize h : site.scalar = op at same observedAddress seen ⊢
    cases op <;> try contradiction
    case LOAD args =>
      rcases args with ⟨imm,src,dst,signed,width⟩
      rw [observedAddress (by simp [dataBase])]
      cases known : decodeGPR s src with
      | none => simp [ScalarRead,known] at seen
      | some value =>
        simpa [addressFrom,ScalarRead,known,same src rfl value known] using seen
  have writes (a : Address) (w : Nat) (seen : ScalarWrite s site.scalar = some (a,w)) :
      (observe pc site address).write = some (a,w) := by
    change (match site.scalar with | .STORE (_,_,_,width) => some (address,width.toNat) | _ => none) = _
    generalize h : site.scalar = op at same observedAddress seen ⊢
    cases op <;> try contradiction
    case STORE args =>
      rcases args with ⟨imm,src,dst,width⟩
      rw [observedAddress (by simp [dataBase])]
      cases known : decodeGPR s dst with
      | none => simp [ScalarWrite,known] at seen
      | some value =>
        simpa [addressFrom,ScalarWrite,known,same dst rfl value known] using seen
  exact ⟨fun a w seen i fit => (granted.2.1 a w (reads a w seen) i fit).1,
    fun a w seen i fit => (granted.2.2 a w (writes a w seen) i fit).1,
    fun a seen => aligned.1 a (reads a 8 seen),
    fun a seen => aligned.2 a (writes a 8 seen), jump⟩

end Discv5.NodeAdd.RISCV64
