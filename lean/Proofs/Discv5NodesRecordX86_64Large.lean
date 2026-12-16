import Proofs.Discv5NodesRecordX86_64Inspect

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation Nonvolatile platformState spills)
open Discv5.Bucket.X86_64 (read_word_unchanged)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000

variable {l : Layout} {s : Cpu}

theorem large (v : l.Valid) (h : HeaderEntry l s) (d : Descriptor l)
    (canonicalShort : canonical (sitePC s.rip 21) = true)
    (length : s.mem.readSize .q (l.item.base+16#64) = d.length)
    (big : 300 < (total d.length).toNat) :
    (∀ dec ver input, NodesRecord.reference dec ver input l.descriptor = ignored input) ∧
    ∃ t, Replay s.rip (continuation s) s (inspectTrace l s d.length ++ finishTrace s) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.regs.rax = total d.length ∧ Nonvolatile s t ∧ platformState t = platformState s ∧
      (∀ a, ¬l.saved.Contains a → t.mem.read a = s.mem.read a) ∧
      (inspectTrace l s d.length ++ finishTrace s).length = 32 := by
  have long : 55 < d.length.toNat := by
    rw [d.size v,d.view.size] at big
    have := (width_bounds d.length).2
    omega
  obtain ⟨u,path,done⟩ := inspect v h d canonicalShort length
  have cursor := done.cursor
  rw [totalTarget,if_pos big] at cursor
  have bound : (inspectTrace l s d.length ++ finishTrace s).length = 32 := by
    rw [inspectTrace,if_pos long]
    rfl
  obtain ⟨saved,link⟩ := saved_after (m := u.mem) h.save
    (fun _ _ => by rw [done.mem]) (fun _ _ => by rw [done.mem]) h.linkExtent
  obtain ⟨t,last,pc,rsp,live,mem,value,regs,platform⟩ :=
    finish h.save cursor done.sp saved h.canonicalReturn link
  refine ⟨d.oversized v big,t,path.append last,pc,rsp,live,value.trans done.size,regs,
    platform.trans done.platform,?_,bound⟩
  intro a outside
  rw [← saved_region h] at outside
  rw [mem,done.mem]
  exact spills_outside h.save 6 (by decide) outside

end Discv5.NodesRecord.X86_64
