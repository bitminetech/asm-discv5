import ImportedProofs.Secp256k1Sign.StepCapacityFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordChange.RISCV64 (projection)

variable {l : LinkLayout} {base : Word} {s t initial : CPU} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

def opened (s : CPU) := execute (prepare.map ordinary) s
def testedScratch (s : CPU) := execute (scratchTest.map ordinary) (opened s)
def scanning (s : CPU) := execute (rangeCode.map ordinary) (testedScratch s)

structure Begin (l : LinkLayout) (base : Word) (s : CPU) : Prop where
  pc : s.pc = base
  code : Installed l base s
  frame : Ready (prepare.map ordinary) s
  scratch : Ready (scratchTest.map ordinary) (opened s)

theorem Begin.fetch (h : Begin l base s) :
    Run l base s (prepare.map ordinary) (opened s) ∧
    Run l base (opened s) (scratchTest.map ordinary) (testedScratch s) ∧
    (testedScratch s).pc = base + (if scratchSize (opened s) < 65536 then 530 else 50) ∧
    (testedScratch s).reg 10 = 1 ∧ Installed l base (testedScratch s) := by
  have init : Fragment l base s (prepare.map ordinary) :=
    .atIndex l 0 0 _ rfl (by repeat' first | exact trivial | refine ⟨fun _ => rfl,?_⟩)
      (by simpa using h.pc)
  have f : Opened s (opened s) := open_frame s
  have entry : Run l base s (prepare.map ordinary) (opened s) := ⟨h.code,init,rfl⟩
  have ip : (opened s).pc = base+40 := f.pc.trans (by rw [h.pc])
  obtain ⟨branch,k,_⟩ := scratch_effect _ base ip
  have test : Run l base (opened s) (scratchTest.map ordinary) (testedScratch s) :=
    ⟨(entry.replay h.frame).2,.atIndex l 20 40 _ rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ ip,rfl⟩
  exact ⟨entry,test,branch,k.trans f.short,(test.replay h.scratch).2⟩

theorem Begin.short (h : Begin l base s) (small : scratchSize (opened s) < 65536) (n capacity : Nat) :
    CapacityExit (testedScratch s) base (preflight (scratchSize (opened s)) b n capacity) := by
  obtain ⟨_,_,ip,k,_⟩ := h.fetch
  rw [if_pos small] at ip
  rw [preflight,if_pos small]
  exact ⟨ip,k⟩

structure StreamStart (b : Stream) (s : CPU) (n : Nat) : Prop where
  length : (count s).toNat = n
  ordered : (start s).toNat + n < 2^64
  aligned : (start s).toNat % 8 = 0
  contents : EventBytes s.mem.read8 (start s) b 0 n

theorem Begin.ready (h : Begin l base s) (space : 65536 ≤ scratchSize (opened s))
    (a : StreamStart b (testedScratch s) total) :
    Run l base (testedScratch s) (rangeCode.map ordinary) (scanning s) ∧
    inScan base b (scanning s) 0 total ∧ counter (scanning s) = 0 ∧
    Installed l base (scanning s) := by
  obtain ⟨_,_,ip,_,code⟩ := h.fetch
  rw [if_neg (Nat.not_lt.mpr space)] at ip
  have range := range_effect (testedScratch s)
  have path := Fragment.atIndex (base := base) l 23 50 (rangeCode.map ordinary) rfl
    ⟨fun _ => rfl,⟨fun _ => rfl,⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩⟩⟩ ip
  refine ⟨⟨code,path,rfl⟩,⟨?_,?_⟩,?_,code.unchanged range.memory⟩
  · rw [scanning,range.pc,ip,BitVec.add_assoc]; rfl
  · rw [scanning,range.cursor,range.stop,range.total,range.memory]
    apply Pending.start
    exact ⟨by rw [BitVec.toNat_add,a.length,Nat.mod_eq_of_lt a.ordered],a.aligned,a.contents⟩
  · rw [counter,scanning,range.total]; rfl

end Discv5.Step.RISCV64
