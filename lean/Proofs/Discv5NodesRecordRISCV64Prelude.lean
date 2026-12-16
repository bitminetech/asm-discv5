import Proofs.Discv5NodesRecordRISCV64Invoke

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)
open Discv5.NodeAdd.RISCV64 (copyPlacement)

theorem prelude (proof : Equal Copy.RISCV64.requirements)
    {l : Layout} {d : Descriptor l} {s : Machine} {p : Placement} {base : Address}
    (small : d.wire.size ≤ 300) (event : WireBytes d (view p s).byteAt)
    (length : mappedBytes (view p s) (l.item.base+16#64) 8 = d.length)
    (offset : mappedBytes (view p s) (l.item.base+8#64) 8 = BitVec.ofNat 64 d.payload)
    (itemApart : ∀ a b, l.item.Contains a → l.record.Contains b → p.physical a ≠ p.physical b)
    (stackApart : ∀ a b, l.message.Contains a → (stack s).Contains b → p.physical a ≠ p.physical b)
    (contiguous : ∀ off, off+8 ≤ 24 → off%8 = 0 → Contiguous p (slot l off))
    (write : ∀ t, Live p s t → ∀ off, off+8 ≤ 24 → off%8 = 0 →
      OrdinaryWordWrite t (slot l off) (p.physical (slot l off)))
    (loan : CopyLoad l p s base) (scratch : ScratchLoan l p s base) :
    ∃ a b u trace, u = invoke l p base b ∧
      BodyReplay base (link s) s (arriveTrace d s base) a ∧
      CopySite d p base s a ∧ Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) a ∧
      Copy.RISCV64.Call (childPC base .copy) a b trace ∧
      trace.length = Target.riscv64.copySteps d.wire.size ∧
      BodyReplay base (link s) b (invokeTrace l base) u ∧ DecodeSite d p base s u := by
  have v := scratch.valid
  have h := scratch.header
  have aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have := loan.alignment
    omega
  obtain ⟨a,path,site⟩ := arrived v h small event length offset itemApart stackApart aligned loan.outputOrdinary contiguous loan.distinct
    (fun a b code hit => scratch.text a b code ((Layout.record_inside v).2 b hit)) loan.buffersDisjoint write
  obtain ⟨b,trace,done,steps,resume⟩ := copy_run proof v h small loan site
  obtain ⟨u,activation,run,decoder⟩ := invoke_run resume scratch small
  exact ⟨a,b,u,trace,activation,path,site,site.entry v h small loan,done,steps,run,decoder⟩

end Discv5.NodesRecord.RISCV64
