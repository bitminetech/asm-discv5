import Proofs.Discv5SessionPutX86_64FindWriteTrace
import Proofs.Discv5SessionPutX86_64ReadBounds
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem prepare_find_no_access {base stop : Address} {s : Cpu}
    (cursor : Cursor base (6 : Site) s)
    (away : ∀ i : Site, sitePC base i ≠ stop) :
    ∃ events, Replay base stop s events (prepared base s) ∧ ∀ e ∈ events, e.write = none ∧ e.read = none := by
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
  refine ⟨[⟨s.rip, 4, none, none⟩, ⟨s7.rip, 3, none, none⟩,
    ⟨s8.rip, 3, none, none⟩, ⟨s9.rip, 3, none, none⟩,
    ⟨s10.rip, 3, none, none⟩, ⟨s11.rip, 3, none, none⟩], ?_, ?_⟩
  · exact ((((h0.1.append h1.1).append h2.1).append h3.1).append h4.1).append h5.1
  · simp


theorem prologue_no_read (s : Cpu) (n : Nat) :
    ∀ e ∈ prologueTrace s n, e.read = none := by
  induction n with
  | zero => simp [prologueTrace]
  | succ n ih =>
    intro e member
    simp only [prologueTrace, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact ih e earlier
    · rfl

theorem reaches_find_wr_bound {stop : Address} {s : Cpu} (live : s.ms = none)
    (loaded : ImageLoaded s.rip s.mem) (lower : 128 ≤ s.regs.rsp.toNat)
    (apart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (away : ∀ i : Site, sitePC s.rip i ≠ stop)
    (canonicalTarget : canonical (findTarget s.rip) = true) :
    ∃ events, Replay s.rip stop s events (findInput s) ∧
      (∀ e ∈ events, WriteBound s e) ∧ (∀ e ∈ events, ReadBound s e) := by
  have preserved (j : Nat) (h : j < 6) : ImageLoaded s.rip (afterPush s j).mem :=
    afterPush_image s j (by omega) loaded apart
  have stops (j : Nat) (h : j < 6) : (afterPush s j).rip ≠ stop := by
    exact away ⟨j, by omega⟩
  have first := pushes live 6 (by omega) preserved stops
  have cursor : Cursor s.rip (6 : Site) (afterPush s 6) :=
    ⟨rfl, live, afterPush_image s 6 (by omega) loaded apart⟩
  obtain ⟨middle, middleRun, noWrites⟩ := prepare_find_no_access cursor away
  obtain ⟨t, _, _, atCall, same, _⟩ := prepare_find cursor away
  subst t
  have last := enter_find atCall (by rw [atCall.here]; exact away 12) canonicalTarget
  have callAddress : (prepared s.rip (afterPush s 6)).regs.rsp - 8#64 = (findInput s).regs.rsp := rfl
  refine ⟨(prologueTrace s 6 ++ middle) ++
    [⟨(prepared s.rip (afterPush s 6)).rip, 5, none,
      some ((prepared s.rip (afterPush s 6)).regs.rsp - 8#64, 8)⟩],
    (first.append middleRun).append last, ?_⟩
  constructor
  · intro e member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (early | mid) | rfl
    · exact prologue_trace_bound s lower 6 (by omega) e early
    · intro p n write
      rw [(noWrites e mid).1] at write
      contradiction
    · rw [callAddress]
      exact call_slot_bound s lower _ _
  · intro e member p n read j hj
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (early | mid) | rfl
    · rw [prologue_no_read s 6 e early] at read
      cases read
    · rw [(noWrites e mid).2] at read
      cases read
    · cases read


theorem invoke_find_wr_bound {stop : Address} {authority : Discv5.SessionFind.X86_64.Authority} {s : Cpu}
    (live : s.ms = none) (loaded : ImageLoaded s.rip s.mem) (lower : 128 ≤ s.regs.rsp.toNat)
    (apart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (away : ∀ i : Site, sitePC s.rip i ≠ stop)
    (canonicalTarget : canonical (findTarget s.rip) = true)
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion (findInput s) stop) :
    ∃ final events childEvents,
      Replay s.rip stop s events final ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) final childEvents ∧
      final.rip = sitePC s.rip (13 : Site) ∧
      final.regs.rax = Discv5.SessionFind.X86_64.resultAddress (findInput s) ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) final ∧
      (∀ e ∈ childEvents, Discv5.SessionFind.X86_64.Granted authority (findInput s) e) ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) final.mem ∧
      (∀ e ∈ events, WriteBound s e) ∧ (∀ e ∈ events, ReadBound s e) := by
  obtain ⟨before, reach, bound⟩ := reaches_find_wr_bound live loaded lower apart away canonicalTarget
  obtain ⟨final, child, run, complete, result, abi, grants, frame⟩ :=
    find_checked_call_at_stop entry (base := s.rip) rfl stopOutside
  refine ⟨final, before ++ child, child, reach.append run, complete,
    complete.2.trans (find_input_resume s), result, abi, grants, frame, ?_⟩
  constructor
  · intro e member
    rcases List.mem_append.mp member with early | inner
    · exact bound.1 e early
    · exact find_child_writes entry complete e inner
  · intro e member
    rcases List.mem_append.mp member with early | inner
    · exact bound.2 e early
    · exact find_child_reads entry complete e inner

end Discv5.SessionPut.X86_64
