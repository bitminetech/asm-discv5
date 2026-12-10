import Proofs.Discv5SessionPutX86_64Access
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
open Discv5.Bucket.X86_64 (spillAddress)
set_option linter.unusedVariables false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def prepareFindTrace (base : Address) (s : Cpu) : List Access :=
  [⟨sitePC base (6 : Site), 4, none, none⟩, ⟨sitePC base (7 : Site), 3, none, none⟩,
    ⟨sitePC base (8 : Site), 3, none, none⟩, ⟨sitePC base (9 : Site), 3, none, none⟩,
    ⟨sitePC base (10 : Site), 3, none, none⟩, ⟨sitePC base (11 : Site), 3, none, none⟩]

theorem prepare_find_public_replay {base stop : Address} {s : Cpu}
    (cursor : Cursor base (6 : Site) s)
    (away : ∀ i : Site, sitePC base i ≠ stop) :
    Replay base stop s (prepareFindTrace base s) (prepared base s) := by
  let s7 : Cpu := {s with
    regs := s.regs.set .rsp (s.regs.rsp - 8#64)
    flags := Flags.sub .q s.regs.rsp 8#64 s.flags
    rip := sitePC base (7 : Site)}
  let s8 : Cpu := {s7 with regs := s7.regs.set .r15 (s7.regs.get .rdi), rip := sitePC base (8 : Site)}
  let s9 : Cpu := {s8 with regs := s8.regs.set .rbx (s8.regs.get .rsi), rip := sitePC base (9 : Site)}
  let s10 : Cpu := {s9 with regs := s9.regs.set .rbp (s9.regs.get .rdx), rip := sitePC base (10 : Site)}
  let s11 : Cpu := {s10 with regs := s10.regs.set .r12 (s10.regs.get .rcx), rip := sitePC base (11 : Site)}
  let s12 : Cpu := {s11 with regs := s11.regs.set .r13 (s11.regs.get .r8), rip := sitePC base (12 : Site)}
  have h0 := subtract_stack_at cursor (by rw [cursor.here]; exact away 6)
  change Replay base stop s _ s7 ∧ Cursor base 7 s7 at h0
  have h1 := move_at (j := 8) h0.2 (by rw [h0.2.here]; exact away 7) .r15 .rdi 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s7 _ s8 ∧ Cursor base 8 s8 at h1
  have h2 := move_at (j := 9) h1.2 (by rw [h1.2.here]; exact away 8) .rbx .rsi 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s8 _ s9 ∧ Cursor base 9 s9 at h2
  have h3 := move_at (j := 10) h2.2 (by rw [h2.2.here]; exact away 9) .rbp .rdx 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s9 _ s10 ∧ Cursor base 10 s10 at h3
  have h4 := move_at (j := 11) h3.2 (by rw [h3.2.here]; exact away 10) .r12 .rcx 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s10 _ s11 ∧ Cursor base 11 s11 at h4
  have h5 := move_at (j := 12) h4.2 (by rw [h4.2.here]; exact away 11) .r13 .r8 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s11 _ s12 ∧ Cursor base 12 s12 at h5
  have path := ((((h0.1.append h1.1).append h2.1).append h3.1).append h4.1).append h5.1
  simpa [prepareFindTrace, cursor.here, s7, s8, s9, s10, s11] using path

def findSetupTrace (s : Cpu) : List Access :=
  (prologueTrace s 6 ++ prepareFindTrace s.rip (afterPush s 6)) ++
    [⟨sitePC s.rip (12 : Site), 5, none, some ((findInput s).regs.rsp, 8)⟩]

theorem reaches_find_public_replay {stop : Address} {s : Cpu} (live : s.ms = none)
    (loaded : ImageLoaded s.rip s.mem) (lower : 128 ≤ s.regs.rsp.toNat)
    (apart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (away : ∀ i : Site, sitePC s.rip i ≠ stop)
    (canonicalTarget : canonical (findTarget s.rip) = true) :
    Replay s.rip stop s (findSetupTrace s) (findInput s) := by
  have preserved (j : Nat) (h : j < 6) : ImageLoaded s.rip (afterPush s j).mem :=
    afterPush_image s j (by omega) loaded apart
  have stops (j : Nat) (h : j < 6) : (afterPush s j).rip ≠ stop := by
    exact away ⟨j, by omega⟩
  have first := pushes live 6 (by omega) preserved stops
  have cursor : Cursor s.rip (6 : Site) (afterPush s 6) :=
    ⟨rfl, live, afterPush_image s 6 (by omega) loaded apart⟩
  have middle := prepare_find_public_replay cursor away
  obtain ⟨t, _, _, atCall, same, _⟩ := prepare_find cursor away
  subst t
  have last := enter_find atCall (by rw [atCall.here]; exact away 12) canonicalTarget
  simpa [findSetupTrace, atCall.here] using (first.append middle).append last

theorem find_setup_trace_public {a b : Cpu} (same : PublicInputs a b) :
    findSetupTrace a = findSetupTrace b := by
  have pro : ∀ n, prologueTrace a n = prologueTrace b n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [prologueTrace, ih, prologueEvent, spillAddress, same.pc, same.sp]
  simp [findSetupTrace, prepareFindTrace, pro, same.pc, (find_input_registers a).1,
    (find_input_registers b).1, same.sp]

theorem lookup_public_replay {aa ab : Discv5.SessionFind.X86_64.Authority}
    {a1 a2 b1 b2 : Discv5.Copy.X86_64.Grants} {sa sb : Address} {a b : Cpu}
    (pa : StagePolicy aa a1 a2 sa a) (pb : StagePolicy ab b1 b2 sb b)
    (lowA : 128 ≤ a.regs.rsp.toNat) (lowB : 128 ≤ b.regs.rsp.toNat)
    (pub : PublicInputs a b) :
    ∃ ua ub events childA childB,
      Replay a.rip sa a events ua ∧ Replay b.rip sb b events ub ∧
      Discv5.SessionFind.X86_64.Completed (findInput a) ua childA ∧
      Discv5.SessionFind.X86_64.Completed (findInput b) ub childB ∧
      childA = childB ∧ ua.rip = sitePC a.rip (13 : Site) ∧ ub.rip = sitePC b.rip (13 : Site) ∧
      ua.regs.rax = ub.regs.rax := by
  have setupA := reaches_find_public_replay pa.live pa.loaded lowA pa.pushApart pa.code.away pa.findCanonical
  have setupB := reaches_find_public_replay pb.live pb.loaded lowB pb.pushApart pb.code.away pb.findCanonical
  obtain ⟨ua, childA, runA, doneA, resultA, abiA, grantsA, frameA⟩ :=
    find_checked_call_at_stop pa.findEntry (base := a.rip) rfl pa.findStop
  obtain ⟨ub, childB, runB, doneB, resultB, abiB, grantsB, frameB⟩ :=
    find_checked_call_at_stop pb.findEntry (base := b.rip) rfl pb.findStop
  have sameChild := actual_find_trace_public pa pb pub doneA doneB
  have sameSetup := find_setup_trace_public pub
  have sameResult := Discv5.SessionFind.X86_64.put_public_result (find_inputs_public pa pb pub)
  refine ⟨ua, ub, findSetupTrace a ++ childA, childA, childB, setupA.append runA, ?_, doneA, doneB,
    sameChild, doneA.2.trans (find_input_resume a), doneB.2.trans (find_input_resume b), ?_⟩
  · rw [sameSetup, sameChild]
    exact setupB.append runB
  · exact resultA.trans (sameResult.trans resultB.symm)

end Discv5.SessionPut.X86_64
