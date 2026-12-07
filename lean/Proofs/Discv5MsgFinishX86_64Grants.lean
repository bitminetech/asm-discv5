import Requirements.Discv5MsgFinishX86_64
import Proofs.Discv5MsgFinishX86_64Restore

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

private theorem site_bytes {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site) :
    0 < (instructionAt i).len ∧
    ∀ j < (instructionAt i).len, let p := sitePC s.rip i + BitVec.ofNat 64 j
      inCode s p ∧ g.executable p := by
  have bound : 0 < (instructionAt i).len ∧ offsets[i.val]! + (instructionAt i).len ≤ 135 := by decide +revert
  refine ⟨bound.1, fun j hj => ?_⟩
  have room : offsets[i.val]! + j < (callerCode s).size := by
    change offsets[i.val]! + j < 135
    omega
  have point := offset_in entry.callerCodeValid room
  have rewritten : sitePC s.rip i + BitVec.ofNat 64 j =
      (callerCode s).base + BitVec.ofNat 64 (offsets[i.val]! + j) := by
    simp only [sitePC, callerCode, BitVec.ofNat_add, BitVec.add_assoc]
  rw [rewritten]
  exact ⟨⟨callerCode s, by simp [code], point⟩,
    entry.codeExecutable (callerCode s) (by simp [code]) _ point⟩

theorem event_granted {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site) :
    Granted g s (event s.rip i) :=
  ⟨(site_bytes entry i).1, (site_bytes entry i).2, by simp [event], by simp [event]⟩

private theorem write_granted {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site)
    (p : Address) (n : Nat) (permit : ∀ j < n, let q := p + BitVec.ofNat 64 j
      ((output s).Contains q ∨ (stack s).Contains q) ∧ g.writable q) :
    Granted g s (writeEvent s.rip i p n) := by
  refine ⟨(site_bytes entry i).1, (site_bytes entry i).2, by simp [writeEvent], ?_⟩
  intro a width h
  cases Option.some.inj h
  exact permit

private theorem read_granted {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site)
    (p : Address) (n : Nat) (permit : ∀ j < n, let q := p + BitVec.ofNat 64 j
      ((input s).Contains q ∨ (stack s).Contains q ∨ (returnSlot s).Contains q) ∧ g.readable q) :
    Granted g s (readEvent s.rip i p n) := by
  refine ⟨(site_bytes entry i).1, (site_bytes entry i).2, ?_, by simp [readEvent]⟩
  intro a width h
  cases Option.some.inj h
  exact permit

private theorem output_granted {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site)
    (off n : Nat) (room : off + n ≤ (output s).size) :
    Granted g s (writeEvent s.rip i (destination s + BitVec.ofNat 64 off) n) := by
  apply write_granted entry
  intro j hj
  have here := output_point entry off n room j hj
  exact ⟨.inl here, entry.outputWritable _ here⟩

private theorem stack_write_granted {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site)
    (slot : Nat) (lo : 0 < slot) (hi : slot ≤ 8) :
    Granted g s (writeEvent s.rip i (spillAddress s slot) 8) := by
  apply write_granted entry
  intro j hj
  have here := slot_inside entry lo hi hj
  exact ⟨.inr here, entry.stackWritable _ here⟩

private theorem stack_read_granted {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site)
    (slot : Nat) (lo : 0 < slot) (hi : slot ≤ 8) :
    Granted g s (readEvent s.rip i (spillAddress s slot) 8) := by
  apply read_granted entry
  intro j hj
  have here := slot_inside entry lo hi hj
  exact ⟨.inr (.inl here), entry.stackReadable _ here⟩

theorem call_granted {g : Authority} {s : Cpu} (entry : Entry g s) (i : Site)
    (isCall : i = 20 ∨ i = 24) : Granted g s (callEvent s i) := by
  rcases isCall with rfl | rfl
  · exact stack_write_granted entry 20 8 (by decide) (by decide)
  · exact stack_write_granted entry 24 8 (by decide) (by decide)

private theorem prologue_granted {g : Authority} {s : Cpu} (entry : Entry g s) (n : Nat)
    (fit : n ≤ 6) (e : Access) (seen : e ∈ prologueTrace s n) : Granted g s e := by
  induction n with
  | zero => simp [prologueTrace] at seen
  | succ n ih =>
    rw [prologueTrace, List.mem_append, List.mem_singleton] at seen
    rcases seen with earlier | rfl
    · exact ih (by omega) earlier
    · have k : n < 6 := by omega
      let site : Site := ⟨n, by
        change n < 36
        omega⟩
      have form : prologueEvent s n = writeEvent s.rip site (spillAddress s (n + 1)) 8 := by
        have width : (instructionAt site).len = if n < 2 then 1 else 2 := by
          have widths : ∀ i : Fin 6, (instructionAt ⟨i.val, Nat.lt_trans i.isLt (by decide : 6 < 36)⟩).len =
              if i.val < 2 then 1 else 2 := by decide
          exact widths ⟨n, k⟩
        change prologueEvent s n =
          (⟨sitePC s.rip site, (instructionAt site).len, none, some (spillAddress s (n + 1), 8)⟩ : Access)
        rw [width]
        rfl
      rw [form]
      exact stack_write_granted entry site (n + 1) (by omega) (by omega)

theorem prepare_granted {g : Authority} {s : Cpu} (entry : Entry g s) (e : Access)
    (seen : e ∈ prepareTrace s) : Granted g s e := by
  have room : 25 ≤ (output s).size := by
    change 25 ≤ 24 + 1 + _ + _
    omega
  simp only [prepareTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with start | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prologue_granted entry 6 (by decide) e start
  · exact event_granted entry 6
  · exact event_granted entry 7
  · exact event_granted entry 8
  · exact event_granted entry 9
  · exact event_granted entry 10
  · exact event_granted entry 11
  · exact event_granted entry 12
  · exact output_granted entry 13 16 8 (by omega)
  · exact output_granted entry 14 0 8 (by omega)
  · exact output_granted entry 15 8 8 (by omega)
  · exact output_granted entry 16 24 1 room
  · exact event_granted entry 17
  · exact event_granted entry 18
  · exact event_granted entry 19

theorem count_granted {g : Authority} {s : Cpu} (entry : Entry g s) (e : Access)
    (seen : e ∈ countTrace s) : Granted g s e := by
  simp only [countTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · exact event_granted entry _
  · exact event_granted entry _
  · apply output_granted entry _ 16 8
    change 16 + 8 ≤ 24 + 1 + _ + _
    omega

theorem restore_granted {g : Authority} {s : Cpu} (entry : Entry g s) (e : Access)
    (seen : e ∈ restoreTrace s) : Granted g s e := by
  simp only [restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact event_granted entry 28
  · exact stack_read_granted entry 29 6 (by decide) (by decide)
  · exact stack_read_granted entry 30 5 (by decide) (by decide)
  · exact stack_read_granted entry 31 4 (by decide) (by decide)
  · exact stack_read_granted entry 32 3 (by decide) (by decide)
  · exact stack_read_granted entry 33 2 (by decide) (by decide)
  · exact stack_read_granted entry 34 1 (by decide) (by decide)
  · apply read_granted entry
    intro j hj
    have here := offset_in entry.returnSlotValid (show j < (returnSlot s).size from hj)
    exact ⟨.inr (.inr here), entry.returnReadable _ here⟩

theorem header_granted {g : Authority} {s u t : Cpu} {trace : List RLPHeader.X86_64.Access}
    (callee : CheckedHeader) (entry : Entry g s) (ready : HeaderReady s u)
    (allowed : RLPHeader.X86_64.Entry g (headerInput s u))
    (done : RLPHeader.X86_64.Completed (headerInput s u) t trace)
    (e : RLPHeader.X86_64.Access) (seen : e ∈ trace) : Granted g s (adaptHeader e) := by
  let child := headerInput s u
  have sp : child.regs.rsp = spillAddress s 8 := child_stack ready.sp
  have out := header_out ready
  obtain ⟨positive, executable, reading, writing⟩ := (callee.memorySafety g child t trace allowed done).1 e seen
  refine ⟨positive, ?_, ?_, ?_⟩
  · intro j hj
    have permit := executable j hj
    exact ⟨⟨headerCode s, by simp [code], permit.1⟩, permit.2⟩
  · intro addr n eq j hj
    cases er : e.read with
    | none => simp [adaptHeader, er] at eq
    | some p =>
      have fields : p = addr ∧ 8 = n := by simpa [adaptHeader, er] using eq
      obtain ⟨rfl, rfl⟩ := fields
      have grant := (reading p er).2 j hj
      change (Region.mk child.regs.rsp 8).Contains _ ∧ _ at grant
      rw [sp] at grant
      exact ⟨.inr (.inl (nested_inside grant.1)), grant.2⟩
  · intro addr n eq j hj
    cases ew : e.write with
    | none => simp [adaptHeader, ew] at eq
    | some p =>
      have fields : p.1 = addr ∧ 1 = n := by simpa [adaptHeader, ew] using eq
      obtain ⟨rfl, rfl⟩ := fields
      have : j = 0 := by omega
      subst j
      have grant := writing p.1 p.2 ew
      change (RLPHeader.X86_64.output (headerInput s u)).Contains p.1 ∧ _ at grant
      rw [out] at grant
      have room := payload_fit s
      have subset := output_slice_sub entry 25 (header (length s)).length (by omega) grant.1
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        (show ((output s).Contains p.1 ∨ (stack s).Contains p.1) ∧ g.writable p.1 from
          ⟨.inl subset, grant.2⟩)

private theorem copy_width {s : Cpu} {e : Copy.X86_64.Observation}
    (seen : e ∈ Copy.X86_64.callTrace (copyTarget s.rip) (payloadStart s) (source s)
      (spillAddress s 8) (length s).toNat) : 0 < e.width := by
  simp only [Copy.X86_64.callTrace, Copy.X86_64.copyTrace, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at seen
  rcases seen with ((rfl | iterations) | rfl | rfl | rfl)
  · exact (by decide : 0 < 3)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp iterations
    exact (by decide : 0 < 2)
  · exact (by decide : 0 < 2)
  · exact (by decide : 0 < 3)
  · exact (by decide : 0 < 1)

theorem copy_granted {g : Authority} {s u t : Cpu} (callee : CheckedCopy) (entry : Entry g s)
    (args : CopyArgs s u) (allowed : Copy.X86_64.Entry (copyGrants g) (copyInput s u))
    (done : Copy.X86_64.Completed (copyInput s u) t
      (Copy.X86_64.callTrace (copyTarget s.rip) (payloadStart s) (source s)
        (spillAddress s 8) (length s).toNat))
    (e : Access) (seen : e ∈ copyTrace s) : Granted g s e := by
  obtain ⟨obs, within, rfl⟩ := List.mem_map.mp seen
  let child := copyInput s u
  have sp : child.regs.rsp = spillAddress s 8 := child_stack args.sp
  have src : Copy.X86_64.source child = input s := by
    change Region.mk u.regs.rsi u.regs.rdx.toNat = _
    rw [args.src, args.len]
    rfl
  have dst : Copy.X86_64.destination child =
      ⟨destination s + BitVec.ofNat 64 (25 + (header (length s)).length), (length s).toNat⟩ := by
    change Region.mk u.regs.rdi u.regs.rdx.toNat = _
    rw [args.dst, args.len, payload_offset]
  obtain ⟨executable, reading, writing⟩ := (callee.memorySafety (copyGrants g) child t _ allowed done).1 obs within
  refine ⟨copy_width within, ?_, ?_, ?_⟩
  · intro j hj
    have permit := executable j hj
    exact ⟨⟨copyCode s, by simp [code], permit.1⟩, permit.2⟩
  · intro addr n eq j hj
    change obs.read = some (addr, n) at eq
    obtain ⟨region, readable⟩ := reading addr n eq j hj
    refine ⟨?_, readable⟩
    rcases region with h | h
    · exact .inl (src ▸ h)
    · change (Region.mk child.regs.rsp 8).Contains _ at h
      rw [sp] at h
      exact .inr (.inl (nested_inside h))
  · intro addr n eq j hj
    cases ew : obs.write with
    | none => simp [adaptCopy, ew] at eq
    | some p =>
      have fields : p = addr ∧ 1 = n := by simpa [adaptCopy, ew] using eq
      obtain ⟨rfl, rfl⟩ := fields
      have : j = 0 := by omega
      subst j
      have permit := writing p ew
      have inside := output_slice_sub entry _ _ (payload_fit s) (dst ▸ permit.1)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        (show ((output s).Contains p ∨ (stack s).Contains p) ∧ g.writable p from ⟨.inl inside, permit.2⟩)

end Discv5.MsgFinish.X86_64
