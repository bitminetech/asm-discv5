import Proofs.Discv5ShellClockRISCV64LinuxCompose
import Proofs.Discv5ShellNowLinuxRISCV64Observations

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

private theorem clockPublic {a b : Machine} {c d : ClockCompletion} {r q : RandomReply}
    (pub : PublicEq a b c d r q) : Discv5.ShellNow.reference c.reply = Discv5.ShellNow.reference d.reply := by
  have same := pub.clock
  cases hc : c.reply <;> cases hd : d.reply <;>
    simp_all [Discv5.ShellNow.reference, Discv5.ShellNow.LinuxRISCV64.publicOperands]

theorem public_return {a b : Machine} {c d : ClockCompletion} {r q : RandomReply}
    (pub : PublicEq a b c d r q) :
    resultStatus (Discv5.ShellNow.reference c.reply) r =
      resultStatus (Discv5.ShellNow.reference d.reply) q := by
  unfold resultStatus
  simp only [clockPublic pub, pub.randomSuccess]

private theorem nested_public (base stack : Address) {c d : ClockCompletion}
    (ops : Discv5.ShellNow.LinuxRISCV64.publicOperands c.reply =
      Discv5.ShellNow.LinuxRISCV64.publicOperands d.reply)
    (writes : c.bytes.map Prod.fst = d.bytes.map Prod.fst) :
    Discv5.ShellNow.LinuxRISCV64.programTrace base stack c =
      Discv5.ShellNow.LinuxRISCV64.programTrace base stack d := by
  let entry : Machine := put (put default .PC base) .x2 stack
  have matchPC : Discv5.ShellNow.LinuxRISCV64.pc entry = base := by
    unfold Discv5.ShellNow.LinuxRISCV64.pc entry
    rw [read_put_other _ .x2 .PC _ (by decide), read_put]
    rfl
  have matchSP : Discv5.ShellNow.LinuxRISCV64.sp entry = stack := by
    unfold Discv5.ShellNow.LinuxRISCV64.sp entry
    rw [read_put]
    rfl
  have childPublic : Discv5.ShellNow.LinuxRISCV64.PublicEq entry entry c d := ⟨rfl, rfl, rfl, ops, writes⟩
  simpa only [matchPC, matchSP] using Discv5.ShellNow.LinuxRISCV64.public_trace_exact childPublic

theorem public_program {a b : Machine} {c d : ClockCompletion} {r q : RandomReply}
    (pub : PublicEq a b c d r q) : programTrace a c r = programTrace b d q := by
  unfold programTrace prologueTrace prologueSpillTrace epilogueTrace epilogueReloadTrace
  rw [pub.entry, pub.stack, pub.output, clockPublic pub, nested_public _ _ pub.clock pub.clockWrites]
  unfold bodyTrace
  have randomEvent : observeRandom (pc b) (destination b) r = observeRandom (pc b) (destination b) q := by
    unfold observeRandom
    rw [pub.randomWriteLength]
  simp only [randomEvent, pub.randomSuccess]

theorem program_calls (s : Machine) (c : ClockCompletion) (r : RandomReply) :
    (programTrace s c r).filterMap directCall = [nestedBase (pc s)] ∧
      (programTrace s c r).filterMap osCall = expectedCalls s c := by
  let child := Discv5.ShellNow.LinuxRISCV64.programTrace (nestedBase (pc s)) (frame (sp s)).base c
  have directChild : (child.map Observation.nested).filterMap directCall = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl
  have childCalls : (child.map Observation.nested).filterMap osCall =
      [.clock ⟨113, 1, (nestedFrame (sp s)).base⟩] := by
    rw [List.filterMap_map]
    change child.filterMap (fun e => e.call.map OSCall.clock) = _
    rw [← List.map_filterMap]
    unfold child
    rw [Discv5.ShellNow.LinuxRISCV64.route_call]
    rfl
  have earlyDirect : (prologueTrace s).filterMap directCall = [] := rfl
  have lateDirect : (epilogueTrace s).filterMap directCall = [] := rfl
  have earlyOS : (prologueTrace s).filterMap osCall = [] := rfl
  have lateOS : (epilogueTrace s).filterMap osCall = [] := rfl
  dsimp only [child] at directChild childCalls
  unfold programTrace expectedCalls
  simp only [List.filterMap_append, earlyDirect, lateDirect, earlyOS, lateOS,
    directChild, childCalls, List.nil_append, List.append_nil]
  unfold bodyTrace
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

end Discv5.ShellClock.RISCV64.Linux
