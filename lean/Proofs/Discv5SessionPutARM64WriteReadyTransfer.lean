import Proofs.Discv5SessionPutARM64CopyReturn
import Proofs.Discv5ENREndpointARM64Memory
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem write_ready_from_frame {base stop : Address} (original reached : State) (untouched : Address → Prop)
    (entry : WriteReady base stop (reached.setMem original.mem))
    (frame : ∀ a, untouched a → reached.mem.cells a = original.mem.cells a)
    (code : ∀ (i : Site) (j : Nat), j < 4 → untouched (sitePC base i + BitVec.ofNat 64 j))
    (rd0 : ∀ i < 8, untouched (reached.readReg64 (.gpr 21)+BitVec.ofNat 64 i))
    (rd1 : ∀ i < 8, untouched (reached.readReg64 (.gpr 21)+8#64+BitVec.ofNat 64 i))
    (rd2 : ∀ i < 8, untouched (reached.readReg64 (.gpr 22)+BitVec.ofNat 64 i))
    (rd3 : ∀ i < 8, untouched (reached.readReg64 (.gpr 22)+8#64+BitVec.ofNat 64 i))
    (writes : ∀ off ∈ [64,72,80,88,96,104], ∀ i < 8, untouched (reached.readReg64 (.gpr 23)+BitVec.ofNat 64 off+BitVec.ofNat 64 i))
    (clock : ∀ i < 8, untouched (reached.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 i))
    (saved : ∀ j < 12, ∀ i < 8, untouched (reached.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 i)) : WriteReady base stop reached := by
  have sameRead (a : Address) (h : ∀ i < 8, untouched (a+BitVec.ofNat 64 i)) : reached.mem.canRead a 8 = original.mem.canRead a 8 :=
    Discv5.ENREndpoint.ARM64.canRead_same a 8 (fun i hi => frame _ (h i hi))
  have sameWrite (a : Address) (h : ∀ i < 8, untouched (a+BitVec.ofNat 64 i)) : reached.mem.canWrite a 8 = original.mem.canWrite a 8 := by
    simp only [Memory.canWrite,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ (fun i hi => frame _ (h i hi))]
  have loaded : ImageLoaded base reached.mem := by
    intro i
    obtain ⟨alignment,exec,word⟩ := entry.loaded i
    have same : ∀ j < 4, reached.mem.cells (sitePC base i+BitVec.ofNat 64 j) = original.mem.cells (sitePC base i+BitVec.ofNat 64 j) := fun j hj => frame _ (code i j hj)
    refine ⟨alignment,?_,?_⟩
    · simpa only [State.setMem,Memory.canExec,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same] using exec
    · simpa only [State.setMem,Discv5.ENREndpoint.ARM64.read32_same _ same] using word
  refine ⟨loaded,entry.stops,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [State.setMem,sameRead _ rd0] using entry.rd0
  · simpa only [State.setMem,sameRead _ rd1] using entry.rd1
  · simpa only [State.setMem,sameRead _ rd2] using entry.rd2
  · simpa only [State.setMem,sameRead _ rd3] using entry.rd3
  · simpa only [State.setMem,sameWrite _ (writes 72 (by simp))] using entry.wr0
  · have h := writes 80 (by simp); have eq : reached.readReg64 (.gpr 23)+72#64+8#64 = reached.readReg64 (.gpr 23)+BitVec.ofNat 64 80 := by bv_omega
    have originalLoan := entry.wr1
    change original.mem.canWrite (reached.readReg64 (.gpr 23)+72#64+8#64) 8 = true at originalLoan
    rw [eq] at originalLoan ⊢
    exact (sameWrite _ h).trans originalLoan
  · simpa only [State.setMem,sameWrite _ (writes 88 (by simp))] using entry.wr2
  · have h := writes 96 (by simp); have eq : reached.readReg64 (.gpr 23)+88#64+8#64 = reached.readReg64 (.gpr 23)+BitVec.ofNat 64 96 := by bv_omega
    have originalLoan := entry.wr3
    change original.mem.canWrite (reached.readReg64 (.gpr 23)+88#64+8#64) 8 = true at originalLoan
    rw [eq] at originalLoan ⊢
    exact (sameWrite _ h).trans originalLoan
  · simpa only [State.setMem,sameWrite _ (writes 104 (by simp))] using entry.counter
  · simpa only [State.setMem,sameRead _ clock] using entry.clock
  · simpa only [State.setMem,sameWrite _ (writes 64 (by simp))] using entry.marker
  · exact entry.separate
  · exact entry.aligned
  · intro j hj; simpa only [State.setMem,sameRead _ (saved j hj)] using entry.saved j hj

structure WriteFrameSafe (base : Address) (reached : State) (untouched : Address → Prop) : Prop where
  code : ∀ (i : Site) (j : Nat), j < 4 → untouched (sitePC base i + BitVec.ofNat 64 j)
  rd0 : ∀ i < 8, untouched (reached.readReg64 (.gpr 21)+BitVec.ofNat 64 i)
  rd1 : ∀ i < 8, untouched (reached.readReg64 (.gpr 21)+8#64+BitVec.ofNat 64 i)
  rd2 : ∀ i < 8, untouched (reached.readReg64 (.gpr 22)+BitVec.ofNat 64 i)
  rd3 : ∀ i < 8, untouched (reached.readReg64 (.gpr 22)+8#64+BitVec.ofNat 64 i)
  writes : ∀ off ∈ [64,72,80,88,96,104], ∀ i < 8, untouched (reached.readReg64 (.gpr 23)+BitVec.ofNat 64 off+BitVec.ofNat 64 i)
  clock : ∀ i < 8, untouched (reached.readReg64 (.gpr 28)+24#64+BitVec.ofNat 64 i)
  saved : ∀ j < 12, ∀ i < 8, untouched (reached.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 i)

theorem write_ready_from_safe {base stop : Address} (original reached : State) (untouched : Address → Prop)
    (entry : WriteReady base stop (reached.setMem original.mem))
    (frame : ∀ a, untouched a → reached.mem.cells a = original.mem.cells a)
    (safe : WriteFrameSafe base reached untouched) : WriteReady base stop reached :=
  write_ready_from_frame original reached untouched entry frame safe.code safe.rd0 safe.rd1 safe.rd2 safe.rd3 safe.writes safe.clock safe.saved
end Discv5.SessionPut.ARM64
