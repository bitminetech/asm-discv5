import Proofs.Discv5ShellOpenX86_64MacOSLoader

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

def slotDelta (op : Operation) : Val :=
  (route .pinned op).slot - ((route .pinned op).stub + 6)

omit host in
theorem offset (base a d : Val) : slide base a + d = slide base (a+d) := by
  rw [slide, slide, BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-linkBase .pinned), ← BitVec.add_assoc a, BitVec.sub_eq_add_neg]

omit host in
theorem reach (base a target n : Val) :
    slide base a + n + (target - (a+n)) = slide base target := by
  rw [offset, offset, BitVec.add_comm (a+n), BitVec.sub_add_cancel]

omit host in
theorem slotAddr (base : Val) (op : Operation) :
    stub base op + 6 + slotDelta op = pointer base op :=
  reach _ _ _ _

theorem stubRun (e : Entry g ep s) (fr : Frame s t) (op : Operation)
    (live : t.ms = none) (pc : t.rip = stub s.rip op)
    (slot : t.mem.readSize .q (pointer s.rip op) = initialTarget s.rip op) :
    LoaderRun (continuation s) [6] t [.loader ⟨stub s.rip op,6,some (pointer s.rip op,8),none⟩]
      (t.setRip (initialTarget s.rip op)) := by
  let instr := ripJump (slotDelta op)
  have size : (route .pinned op).stubCode.length = 6 := by cases op <;> decide +kernel
  have enc : decode (((route .pinned op).stubCode.drop 0).take 6) = some instr := by
    cases op <;> decide +kernel
  have value : t.mem.readSize .q (t.rip + 6 + slotDelta op) = initialTarget s.rip op := by
    rw [pc, slotAddr]; exact slot
  have checked : canonical (initialTarget s.rip op) = true := by
    unfold initialTarget
    split
    · exact (e.codeGrant _ (loaderBase e (helperMember s op) (by change 0 < 10; decide))).2
    · exact (e.targets _ (.inr ⟨op, rfl⟩)).1
  have run := loaderStep e fr (stubMember s op) (e.stubLoaded op) 0 instr size
    (by change 0 + 6 ≤ 6; decide) (by change 0 < 6; decide) enc
    (by simpa [stubText] using pc) live
    (Discv5.ShellClose.X86_64.MacOS.ripJump_effect t _ _ live value checked)
  have obs : loaderAccess t instr = ⟨stub s.rip op,6,some (pointer s.rip op,8),none⟩ := by
    simp only [instr, ripJump, loaderAccess, Ea.addr, Ea.offset, pc]
    change Access.mk _ _ (some (stub s.rip op + 6 + slotDelta op,8)) _ = _
    rw [slotAddr]
  rw [obs] at run
  exact run

end Discv5.ShellOpen.X86_64.MacOS
