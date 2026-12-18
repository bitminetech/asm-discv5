import Proofs.Discv5HandleMessageX86_64Jumps
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Discv5.Bucket.X86_64 (offset_in call_effect)

def relativeDecoder (m : Mem) (atPC : Address) :=
  ((m.readSize .d (atPC + 1)).truncate 32).signExtend 64

def DecoderLinked (base : Address) (m : Mem) (parser : Address) :=
  m.read (sitePC base 26) = 0xe8#8 ∧
    sitePC base 27 + relativeDecoder m (sitePC base 26) = parser

theorem decoder_jump {initial s : Cpu} {parser : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 26 s)
    (linked : DecoderLinked initial.rip s.mem parser) (allowed : canonical parser = true) :
    Replay initial.rip (continuation initial) s
      [⟨sitePC initial.rip 26,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 27)).setRip parser) := by
  have off : (s.rip - initial.rip).toNat = 114 := by
    rw [cur.pc,sitePC,BitVec.add_comm,BitVec.add_sub_cancel]; rfl
  have fetched : fetch initial.rip s =
      some ⟨.call (.rel (relativeDecoder s.mem s.rip)),5⟩ := by
    have byte : s.mem.read s.rip = 0xe8#8 := cur.pc.symm ▸ linked.1
    simp only [fetch,off,byte,if_true,relativeDecoder]
  have away : s.rip ≠ continuation initial := by
    intro eq
    apply entry.returnOutside
    rw [← eq,cur.pc]
    exact offset_in entry.codeValid (show 114 < Image.x86_64.length by decide)
  have ret : s.rip + 5#64 = sitePC initial.rip 27 := by
    rw [cur.pc]; exact site_add _ 26 27 _ rfl
  have dest : s.rip + 5#64 + relativeDecoder s.mem s.rip = parser := by
    rw [ret,cur.pc]; exact linked.2
  have step := Replay.next cur.live away fetched (.done _)
  rw [call_effect _ _ cur.live (by rw [dest]; exact allowed),dest,ret] at step
  change Replay _ _ _ [⟨s.rip,5,none,some (s.regs.rsp-8,8)⟩] _ at step
  rw [cur.pc] at step
  exact step

end Discv5.HandleMessage.X86_64
