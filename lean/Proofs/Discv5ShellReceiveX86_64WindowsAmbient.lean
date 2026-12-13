import Proofs.Discv5ShellReceiveX86_64WindowsExchange
import Proofs.Discv5ShellNowX86_64Windows
import Proofs.Discv5ShellEndpointX86_64Authority

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Completion Untouched completion_untouched)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

/-- The dispatch and synchronous ABI imports retain the x64 nonvolatile
vector registers, direction flag, segment bases and MXCSR control bits. -/
def Ambient (s t : Cpu) : Prop :=
  (∀ r : XmmReg, r ∈ [.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15] →
    t.xmm.get r = s.xmm.get r) ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  (t.mxcsr &&& 0xffffffc0#32) = (s.mxcsr &&& 0xffffffc0#32)

theorem Ambient.refl (s : Cpu) : Ambient s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u :=
  ⟨fun r hr => (b.1 r hr).trans (a.1 r hr), b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩

private def ambientView (s : Cpu) :=
  (s.xmm, s.flags.df, s.fsBase, s.gsBase, s.mxcsr &&& 0xffffffc0#32)

private theorem view_implies {s t : Cpu} (view : ambientView t = ambientView s) : Ambient s t := by
  simp only [ambientView, Prod.mk.injEq] at view
  exact ⟨fun r _ => congrArg (fun x => Xmms.get x r) view.1, view.2⟩

private theorem view_rip (s : Cpu) (v : Val) : ambientView (s.setRip v) = ambientView s := rfl
private theorem view_halt (s : Cpu) (e : MsErr) : ambientView (s.halt e) = ambientView s := by cases h : s.ms <;> simp [Cpu.halt, Cpu.stopped, ambientView, h]
private theorem view_flags (s : Cpu) (f : Flags) :
    ambientView (s.setFlags f) = (s.xmm, f.df, s.fsBase, s.gsBase, s.mxcsr &&& 0xffffffc0#32) := rfl
private theorem view_reg (s : Cpu) (sz : Size) (r : GPR) (v : Val) :
    ambientView (s.setReg sz r v) = ambientView s := rfl
private theorem view_mem (s : Cpu) (sz : Size) (a v : Val) :
    ambientView (s.writeMem sz a v) = ambientView s := rfl
private theorem view_undef (s : Cpu) : ambientView s.undefBit.2 = ambientView s := rfl
private theorem view_push (s : Cpu) (sz : Size) (v : Val) :
    ambientView (s.push sz v) = ambientView s := rfl
private theorem view_pop (s : Cpu) (sz : Size) :
    ambientView (s.popValue sz).2 = ambientView s := rfl
private theorem view_checked (s : Cpu) (v : Val) :
    ambientView (s.setRipChecked v) = ambientView s := by
  unfold Cpu.setRipChecked
  split
  · rfl
  · apply view_halt
private theorem view_write (s : Cpu) (sz : Size) (nr : Val) (dst : Operand) (v : Val) :
    ambientView (s.writeOperand sz nr dst v) = ambientView s := by
  cases dst <;> try rfl
  simp only [Cpu.writeOperand]
  exact view_halt _ _

local macro "wrapper_ambient" live:ident : tactic =>
  `(tactic| (
    have liveState := $live
    apply view_implies
    simp only [step, Cpu.stopped, liveState, Option.isSome_none, Bool.false_eq_true, if_false,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked, Operand.isMem, wellFormed2,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.not_false,
      Bool.not_true, if_true,
      view_rip, view_halt, view_reg, view_mem, view_write, view_push, view_pop, view_checked,
      view_flags, view_undef, Flags.sub, Flags.add, Flags.logic, Flags.fromResult]
    <;> (try rfl)
    <;> (try (split <;> simp only [view_rip, view_halt, view_reg, view_mem, view_push,
      view_pop, view_checked, view_write, view_flags, view_undef, stringIter]))
    <;> (try rfl)
    <;> (try (split <;> simp only [view_rip, view_halt, view_reg, view_mem, view_push,
      view_pop, view_checked, view_write, view_flags, view_undef, stringIter]))
    <;> (try rfl)
  ))

private theorem ambient_slots_0 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 0 ≤ slot.val) (high : slot.val < 8)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 0 ≤ n at low
  change n < 8 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_8 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 8 ≤ slot.val) (high : slot.val < 16)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 8 ≤ n at low
  change n < 16 at high
  have options : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_16 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 16 ≤ slot.val) (high : slot.val < 24)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 16 ≤ n at low
  change n < 24 at high
  have options : n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_24 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 24 ≤ slot.val) (high : slot.val < 32)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 24 ≤ n at low
  change n < 32 at high
  have options : n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_32 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 32 ≤ slot.val) (high : slot.val < 40)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 32 ≤ n at low
  change n < 40 at high
  have options : n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_40 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 40 ≤ slot.val) (high : slot.val < 48)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 40 ≤ n at low
  change n < 48 at high
  have options : n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_48 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 48 ≤ slot.val) (high : slot.val < 56)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 48 ≤ n at low
  change n < 56 at high
  have options : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_56 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 56 ≤ slot.val) (high : slot.val < 64)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 56 ≤ n at low
  change n < 64 at high
  have options : n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_64 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 64 ≤ slot.val) (high : slot.val < 72)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 64 ≤ n at low
  change n < 72 at high
  have options : n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_72 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 72 ≤ slot.val) (high : slot.val < 80)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 72 ≤ n at low
  change n < 80 at high
  have options : n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live

private theorem ambient_slots_80 (slot : Fin chunks.length) (s : Cpu) (instr : Instr)
    (low : 80 ≤ slot.val) (high : slot.val < 82)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 80 ≤ n at low
  change n < 82 at high
  have options : n = 80 ∨ n = 81 := by omega
  rcases options with rfl | rfl
  all_goals cases decoded
  all_goals wrapper_ambient live
  split
  · rfl
  · exact view_halt _ _

theorem instruction_ambient (site : Site) (s : Cpu) (instr : Instr)
    (decoded : decode site.encoding = some instr) (live : s.ms = none) : Ambient s (step instr s) := by
  cases site with
  | wrapper slot =>
    by_cases bound0 : slot.val < 8
    · exact ambient_slots_0 slot s instr (by omega) bound0 decoded live
    by_cases bound8 : slot.val < 16
    · exact ambient_slots_8 slot s instr (by omega) bound8 decoded live
    by_cases bound16 : slot.val < 24
    · exact ambient_slots_16 slot s instr (by omega) bound16 decoded live
    by_cases bound24 : slot.val < 32
    · exact ambient_slots_24 slot s instr (by omega) bound24 decoded live
    by_cases bound32 : slot.val < 40
    · exact ambient_slots_32 slot s instr (by omega) bound32 decoded live
    by_cases bound40 : slot.val < 48
    · exact ambient_slots_40 slot s instr (by omega) bound40 decoded live
    by_cases bound48 : slot.val < 56
    · exact ambient_slots_48 slot s instr (by omega) bound48 decoded live
    by_cases bound56 : slot.val < 64
    · exact ambient_slots_56 slot s instr (by omega) bound56 decoded live
    by_cases bound64 : slot.val < 72
    · exact ambient_slots_64 slot s instr (by omega) bound64 decoded live
    by_cases bound72 : slot.val < 80
    · exact ambient_slots_72 slot s instr (by omega) bound72 decoded live
    exact ambient_slots_80 slot s instr (by omega) slot.isLt decoded live
  | pollThunk | receiveThunk | errorThunk =>
    cases decoded
    all_goals wrapper_ambient live

theorem native_return_ambient (c : Completion) (status : BitVec 32) (m : Mem) (s : Cpu) :
    Ambient s (nativeReturn c status m s) := (completion_untouched c s).2

theorem Replay.ambient {g api owner socket s out old final trace effects}
    (run : Replay g api owner socket s old trace effects out final) : Ambient s out := by
  induction run with
  | done => exact .refl _
  | instruction site instr live _ _ _ decoded _ _ ih =>
      exact (instruction_ambient site _ instr decoded live).trans ih
  | clock completion _ _ _ entry child _ ih =>
      exact (show Ambient _ _ from (Discv5.ShellNow.X86_64.Windows.abi_proof _ _ _ _ _ _ entry child).2.2.2.2).trans ih
  | endpoint _ _ _ entry _ _ child _ ih =>
      have same := (Discv5.ShellEndpoint.X86_64.prove .windows).effects _ _ _ _ entry child
      exact (show Ambient _ _ from ⟨fun r _ => congrArg (fun x => Xmms.get x r) same.2.2.2.2.1,
        same.1, same.2.2.1, same.2.2.2.1, congrArg (fun x => x &&& 0xffffffc0#32) same.2.2.2.2.2.1⟩).trans ih
  | poll _ _ _ _ _ _ _ _ _ ih =>
      exact (native_return_ambient _ _ _ _).trans ih
  | receive _ _ _ _ _ _ _ _ _ _ ih =>
      exact (native_return_ambient _ _ _ _).trans ih
  | lastError _ _ _ _ _ _ _ _ _ ih =>
      exact (native_return_ambient _ _ _ _).trans ih

theorem Refines.abi {g api table owner socket deadline result effects out trace actual final}
    (entry : Entry g api table socket deadline owner)
    (spec : Refines g api owner socket deadline result effects)
    (run : Replay g api owner socket owner none trace actual out final)
    (atReturn : out.rip = resume owner)
    (inputs : actual.map Effect.input = effects.map Effect.input) :
    Returned owner out ∧ Ambient owner out := by
  obtain ⟨_, _, _, returned, _, _, _, _, _⟩ := spec.finished entry run atReturn inputs
  exact ⟨returned, run.ambient⟩

end Discv5.ShellReceive.X86_64.Windows
