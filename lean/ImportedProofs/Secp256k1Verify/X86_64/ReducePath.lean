import ImportedProofs.Secp256k1Verify.X86_64.Reduce
import ImportedProofs.Secp256k1Verify.X86_64.RangeGrants
import ImportedProofs.Secp256k1Verify.X86_64.Admission

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants dataEvents data_grants_of_events localAccesses move_effect execute_append)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)
open Crypto.P256.PointLoad.X86_64 (parentTrace modulusWordsAt)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

private theorem register_move_data (s : Cpu) (dst src : GPR) :
    localAccesses s (Crypto.Poly1305.X86_64.move dst src) = some [] := by rfl

set_option linter.unusedSimpArgs false in
private theorem subtract_word_data (s : Cpu) (carried : Bool) (dst : GPR) (off : Val) (width : Nat) :
    localAccesses s ⟨.bin (if carried then .sbb else .sub) .q (.reg dst) (.mem (fromReg .r15 off)), width⟩ =
      some [⟨false, s.regs.get .r15 + off, 8⟩] := by
  cases carried <;>
    simp [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

set_option linter.unusedSimpArgs false in
theorem subtract_reads (s : Cpu) (live : s.ms = none) :
    dataEvents subtractOrder s = some (boundReads (s.regs.get .r15)) := by
  simp (config := {decide := true, failIfUnchanged := false}) only [subtractOrder, dataEvents, register_move_data,
    show ∀ s dst off width, localAccesses s ⟨.bin .sub .q (.reg dst) (.mem (fromReg .r15 off)), width⟩ =
      some [⟨false, s.regs.get .r15 + off, 8⟩] from fun s dst off width => subtract_word_data s false dst off width,
    show ∀ s dst off width, localAccesses s ⟨.bin .sbb .q (.reg dst) (.mem (fromReg .r15 off)), width⟩ =
      some [⟨false, s.regs.get .r15 + off, 8⟩] from fun s dst off width => subtract_word_data s true dst off width,
    Option.bind_some, Option.map_some, move_effect, step_sub_operand, step_sbb_operand, Cpu.setRip,
    Cpu.setReg, Cpu.setFlags, live, Regs.get_set_same, Regs.get_set_ne,
    boundReads, List.cons_append, List.nil_append, List.map_cons, List.map_nil]

def reducedTrace (u : Cpu) := parentTrace subtractOrder u ++ flagEvents selectReduced (execute subtractOrder u)

theorem Entry.reduce_stage {s u : Cpu} {a : Authority} (h : Entry s a) (off : Nat)
    (pc : u.rip = s.rip + BitVec.ofNat 64 off) (live : u.ms = none)
    (ptr : u.regs.get .r15 = s.rip + 0x1830#64) (text : loaded instructions s.rip u)
    (sub : checkPath off subtractOrder = true) (select : checkFlagPath (off + 27) selectReduced = true) :
    LinkedReplay (fullFamily s.rip) a u (reducedTrace u) (execute reduceOrder u) := by
  let t := execute subtractOrder u
  have before := subtract_effect u live
  have after := select_effect t before.live
  let code := h.executable .verify
  have data : DataGrants a subtractOrder u := by
    apply data_grants_of_events (subtract_reads u live)
    intro access member p byte
    simp only [boundReads, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨delta, hOff, rfl⟩ := member
    rw [ptr] at byte
    rcases hOff with eq | eq | eq | eq <;> subst delta
    · exact checked_access false h.image.extent h.image.read 0x1830 8
        (by change 0x1830 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1838 8
        (by change 0x1838 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1840 8
        (by change 0x1840 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1848 8
        (by change 0x1848 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
  have run1 := path_replay sub pc text ⟨code.code, code.separate⟩ data before.live
  have atSelect : t.rip = s.rip + BitVec.ofNat 64 (off + 27) := by
    rw [before.pc, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have forms (i : Instr) (member : i ∈ selectReduced) : RegisterFlags i := by
    simp only [selectReduced, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact .move _ _ _
  have run2 := flag_path_replay select forms atSelect before.live (run1.keeps_code code text) ⟨code.code, code.separate⟩
  rw [reduceOrder, execute_append]
  exact (widen_replay run1).append run2

end Discv5.Imported.Secp256k1Verify.X86_64
