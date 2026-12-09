import Proofs.Discv5ShellNowX86_64MacOSGrants
import Proofs.Discv5ShellNowX86_64LinuxConcurrency

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
open Discv5.ENREndpoint.X86_64 (region_offset)
open Discv5.ShellNow.X86_64.Linux (ReadEq readEq_write commute_one commute_many)
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem peer_return {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (a : Val) (b : BitVec 8)
    (outside : Peer s a) : continuation (patch s a b) = continuation s := by
  unfold continuation patch
  apply Mem.readN_congr
  intro j fit
  apply Mem.read_write_ne
  intro equal
  exact outside.2.2.2 (equal ▸ region_offset _ e.returnValid j fit)

theorem peer_slot {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (a : Val) (b : BitVec 8)
    (outside : Peer s a) : (patch s a b).mem.readSize .q (importSlot s.rip).base = api := by
  rw [← e.slotValue]
  apply Mem.readN_congr
  intro j fit
  apply Mem.read_write_ne
  intro equal
  exact outside.2.1 (equal ▸ region_offset _ e.slotValid j fit)

theorem peer_entry {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (a : Val) (b : BitVec 8)
    (outside : Peer s a) : Entry g api (patch s a b) := by
  have returned := peer_return e a b outside
  refine { e with loaded := ?_, slotValue := ?_, resume := ?_, apiOutside := ?_, returnOutside := ?_ }
  · intro i fit
    change (s.mem.write a b).read (s.rip + BitVec.ofNat 64 i) = _
    rw [Mem.read_write_ne]
    · exact e.loaded i fit
    · intro eq; exact outside.1 (eq ▸ region_offset _ e.codeValid i fit)
  · exact peer_slot e a b outside
  · change canonical (continuation (patch s a b)) = true ∧ g.executable (continuation (patch s a b))
    rw [returned]; exact e.resume
  · change ¬(text s.rip).Contains api ∧ api ≠ continuation (patch s a b)
    rw [returned]; exact e.apiOutside
  · change ¬(text s.rip).Contains (continuation (patch s a b))
    rw [returned]; exact e.returnOutside

theorem peer_public {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion)
    (a : Val) (b : BitVec 8) (outside : Peer s a) : PublicEq api api s (patch s a b) c c :=
  ⟨rfl, rfl, (peer_return e a b outside).symm, rfl, rfl⟩

theorem result_memory {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (finished api c s).mem = s.mem.writeSize .q (s.regs.rsp - 16) (s.rip + 15) := by
  change (released api c s).mem = _
  rw [released_mem e c]
  exact called_mem api s

theorem result_commutes {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion)
    (a : Val) (b : BitVec 8) (outside : Peer s a) :
    ReadEq (finished api c (patch s a b)).mem ((finished api c s).mem.write a b) := by
  rw [result_memory (peer_entry e a b outside) c, result_memory e c]
  change ReadEq ((s.mem.write a b).writeSize .q (s.regs.rsp - 16) (s.rip + 15))
    ((s.mem.writeSize .q (s.regs.rsp - 16) (s.rip + 15)).write a b)
  unfold Mem.writeSize
  apply commute_many (fun _ => rfl)
  intro i fit equal
  change i < 8 at fit
  exact outside.2.2.1 (equal ▸ region_offset _ e.frameValid i (by change i < 16; omega))

end Discv5.ShellNow.X86_64.MacOS
