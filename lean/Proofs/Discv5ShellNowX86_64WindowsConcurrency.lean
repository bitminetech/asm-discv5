import Proofs.Discv5ShellNowX86_64WindowsGrants
import Proofs.Discv5ShellNowX86_64LinuxConcurrency

namespace Discv5.ShellNow.X86_64.Windows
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
  exact outside.2.2.2.2 (equal ▸ region_offset _ e.returnValid j fit)

theorem peer_slot {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (a : Val) (b : BitVec 8)
    (outside : Peer s a) : (patch s a b).mem.readSize .q (importSlot s.rip).base = api := by
  rw [← e.slotValue]
  apply Mem.readN_congr
  intro j fit
  apply Mem.read_write_ne
  intro equal
  exact outside.2.2.1 (equal ▸ region_offset _ e.slotValid j fit)

theorem peer_entry {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (a : Val) (b : BitVec 8)
    (outside : Peer s a) : Entry g api (patch s a b) := by
  have returned := peer_return e a b outside
  refine { e with main := ?_, imported := ?_, slotValue := ?_, resume := ?_, apiOutside := ?_, returnOutside := ?_ }
  · intro i fit
    change (s.mem.write a b).read (s.rip + BitVec.ofNat 64 i) = _
    rw [Mem.read_write_ne]
    · exact e.main i fit
    · intro eq; exact outside.1 (eq ▸ region_offset _ e.codeValid i fit)
  · intro i fit
    change (s.mem.write a b).read ((importCode s.rip).base + BitVec.ofNat 64 i) = _
    rw [Mem.read_write_ne]
    · exact e.imported i fit
    · intro eq; exact outside.2.1 (eq ▸ region_offset _ e.importValid i fit)
  · exact peer_slot e a b outside
  · change canonical (continuation (patch s a b)) = true ∧ g.executable (continuation (patch s a b))
    rw [returned]; exact e.resume
  · change ¬(text s.rip).Contains api ∧ ¬(importCode s.rip).Contains api ∧ api ≠ continuation (patch s a b)
    rw [returned]; exact e.apiOutside
  · change ¬(text s.rip).Contains (continuation (patch s a b)) ∧ ¬(importCode s.rip).Contains (continuation (patch s a b))
    rw [returned]; exact e.returnOutside

theorem peer_public {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion)
    (a : Val) (b : BitVec 8) (outside : Peer s a) : PublicEq api api s (patch s a b) c c :=
  ⟨rfl, rfl, (peer_return e a b outside).symm, rfl, rfl, rfl⟩

theorem called_mem (s : Cpu) : (called s).mem = s.mem.writeSize .q (s.regs.rsp - 48) (s.rip + 14) := by
  change (arguments s).mem.writeSize .q ((arguments s).regs.rsp - 8) (s.rip + 14) = _
  rw [arguments_mem, arguments_sp]
  congr 1
  bv_decide

theorem result_memory {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (finished api c s).mem =
      (c.writeHome (s.regs.rsp - 48)
        (s.mem.writeSize .q (s.regs.rsp - 48) (s.rip + 14))).writeSize .q (s.regs.rsp - 8) c.value := by
  change (divided api c s).mem = _
  rw [(divided_info e c).2.1, returned_memory, called_mem]

theorem commute_home {m n : Mem} {a p : Val} {b : BitVec 8}
    (writes : List (Fin 32 × BitVec 8)) (same : ReadEq n (m.write a b))
    (away : ∀ i : Fin 32, a ≠ p + 8 + BitVec.ofNat 64 i.val) :
    ReadEq (writes.foldl (fun data (i, byte) => data.write (p + 8 + BitVec.ofNat 64 i.val) byte) n)
      ((writes.foldl (fun data (i, byte) => data.write (p + 8 + BitVec.ofNat 64 i.val) byte) m).write a b) := by
  induction writes generalizing m n with
  | nil => exact same
  | cons pair rest ih =>
    obtain ⟨i, value⟩ := pair
    simp only [List.foldl_cons]
    apply ih
    intro q
    exact (readEq_write same _ _ q).trans (commute_one m a _ b value (away i) q)

theorem result_commutes {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion)
    (a : Val) (b : BitVec 8) (outside : Peer s a) :
    ReadEq (finished api c (patch s a b)).mem ((finished api c s).mem.write a b) := by
  rw [result_memory (peer_entry e a b outside) c, result_memory e c]
  unfold Mem.writeSize
  apply commute_many
  · unfold Completion.writeHome
    apply commute_home
    · apply commute_many (fun _ => rfl)
      intro i fit equal
      change i < 8 at fit
      exact outside.2.2.2.1 (equal ▸ region_offset _ e.frameValid i (by change i < 48; omega))
    · intro i equal
      exact outside.2.2.2.1 (equal ▸ homeByte e i)
  · intro i fit equal
    exact outside.2.2.2.1 (equal ▸ outputByte e i fit)

end Discv5.ShellNow.X86_64.Windows
