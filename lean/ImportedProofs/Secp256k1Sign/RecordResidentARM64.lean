import ImportedProofs.Secp256k1Sign.RecordToSignerARM64
import ImportedProofs.Secp256k1Sign.RecordTailRunARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

def Resident (pc : Address) (n : Nat) (word : Nat → BitVec 32) (m : Memory) : Prop :=
  ∀ i : Fin n,
    let addr := pc + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ m.canExec addr 4 = true ∧ m.read32 addr = word i.val

structure ResidentCall (work pc back : Address) (n : Nat) (word : Nat → BitVec 32) (m : Memory) : Prop where
  image : Resident pc n word m
  valid : Region.Valid ⟨pc,4*n⟩
  apart : ∀ q, (⟨pc,4*n⟩ : Region).Contains q → ¬storage work 2032 96 q
  separate : (⟨pc,4*n⟩ : Region).Disjoint ⟨work,2112⟩
  aligned : back.toNat % 4 = 0
  outside : ¬ (⟨pc,4*n⟩ : Region).Contains back
  resume : m.canExec back 4 = true

variable {work pc back : Address} {n : Nat} {word : Nat → BitVec 32} {m t : Memory}

theorem ResidentCall.transport (h : ResidentCall work pc back n word m)
    (cells : ∀ q, (⟨pc,4*n⟩ : Region).Contains q → t.cells q = m.cells q)
    (exec : ∀ q, (⟨pc,4*n⟩ : Region).Contains q → t.canExec q 4 = m.canExec q 4)
    (link : t.canExec back 4 = m.canExec back 4) : ResidentCall work pc back n word t := by
  refine ⟨?_,h.valid,h.apart,h.separate,h.aligned,h.outside,link.trans h.resume⟩
  intro k
  obtain ⟨aligned,fetch,bits⟩ := h.image k
  let a := pc + BitVec.ofNat 64 (4 * k.val)
  have extent : pc.toNat + 4*n ≤ 2^64 := h.valid
  have same : CellsOnRange t m a 4 := by
    intro j hj
    apply cells
    simpa only [a,BitVec.ofNat_add,BitVec.add_assoc] using
      (offset_in (i := 4*k.val+j) extent (by omega))
  refine ⟨aligned,(exec _ (offset_in extent (by omega))).trans fetch,?_⟩
  have low := congrArg (fun data : BitVec 64 => data.setWidth 32)
    (readSized_cells_eq _ _ a .W32 false same)
  have eq : t.read32 a = m.read32 a := by
    simpa [Memory.readSized,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      using low
  exact eq.trans bits

theorem ResidentCall.updated (h : ResidentCall work pc back n word m)
    (kept : RecordBuild.Stable work 2032 96 m t) : ResidentCall work pc back n word t :=
  h.transport (fun q hit => kept.outside q (h.apart q hit)) (fun q _ => kept.exec q 4) (kept.exec _ _)

end Discv5.RecordBuild.ARM64
