import Proofs.Discv5RequestMessageX86_64Loop

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spills spillAddress)

set_option maxRecDepth 14000
set_option maxHeartbeats 3400000
set_option linter.unusedSimpArgs false

def listTag (s : Cpu) : BitVec 8 := BitVec.ofNat 8 (192 + (distanceBody (distances s)).length)

def addTag (s : Cpu) (pc : Address) : Cpu :=
  let operand := s.getReg .d .rax
  {s with
    regs := s.regs.set .rax (Value.trunc .d (Flags.addResult .d operand 191))
    flags := Flags.add .d operand 191 s.flags
    rip := pc}

theorem Cursor.addTagAt {auth : Authority} {s t : Cpu} (entry : Entry auth s) (cursor : Cursor s 39 t) :
    let u := addTag t (sitePC s.rip 40)
    Replay s.rip (continuation s) t [event s.rip 39] u ∧ Cursor s 40 u := by
  refine cursor.scalar (j := 40) entry ?_ rfl rfl rfl ?_
  · change step ⟨.bin .add .d (.reg .rax) (.imm 191), 5⟩ t = _
    simp [step, Cpu.stopped, cursor.live, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, addTag, Value.writeView, Value.trunc, Size.mask, cursor.pc,
      site_add _ 39 40 5#64 rfl, Regs.get, Cpu.getReg]
  · exact congrArg (fun p => (⟨p, 5, none, none⟩ : Access)) cursor.pc

private theorem truncate_small_d (n : Nat) (fit : n < 2^32) :
    Value.trunc .d (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n).toNat &&& (2^32-1) = (BitVec.ofNat 64 n).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_of_lt_two_pow fit]

private theorem truncate_small_b (n : Nat) (fit : n < 2^8) :
    Value.trunc .b (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n).toNat &&& (2^8-1) = (BitVec.ofNat 64 n).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_of_lt_two_pow fit]

theorem Cursor.writeTagAt {auth : Authority} {s t : Cpu} (entry : Entry auth s) (cursor : Cursor s 40 t)
    (ptr : t.regs.r12 = prefixEnd s) (value : (t.getReg .b .rax).truncate 8 = listTag s) :
    let u := {t with mem := t.mem.write (prefixEnd s) (listTag s), rip := sitePC s.rip 41}
    Replay s.rip (continuation s) t [writeEvent s.rip 40 (prefixEnd s) 1] u ∧ Cursor s 41 u := by
  have normalized : t.mem.writeSize .b (prefixEnd s) (t.getReg .b .rax) =
      t.mem.write (prefixEnd s) (listTag s) := by
    change t.mem.write (prefixEnd s) ((t.getReg .b .rax).truncate 8) = _
    rw [value]
  have frame := cursor.frame.tempWrite entry .b 9 (t.getReg .b .rax) (by decide)
  change StackFrame s (t.mem.writeSize .b (prefixEnd s) (t.getReg .b .rax)) at frame
  rw [normalized] at frame
  refine ⟨cursor.instruction entry ?_ ?_, rfl, cursor.live, frame, cursor.stable⟩
  · change step ⟨.mov .b (.mem (relative .r12 0#64)) (.reg .rax), 4⟩ t = _
    have address (pc : Address) : (relative .r12 0#64).addr t pc = prefixEnd s := by
      simp [Ea.addr, Ea.offset, MsgFinish.X86_64.relative, Regs.get, ptr]
    rw [step_mov_mem_reg .b _ .rax cursor.live rfl, address, cursor.pc, site_add _ 40 41 4#64 rfl]
    change {t with mem := t.mem.writeSize .b (prefixEnd s) (t.getReg .b .rax), rip := sitePC s.rip 41} = _
    rw [normalized]
  · change (⟨t.rip, 4, none, some ((relative .r12 0#64).addr t (t.rip + 4#64), 1)⟩ : Access) = _
    have address : (relative .r12 0#64).addr t (t.rip + 4#64) = prefixEnd s := by
      simp [Ea.addr, Ea.offset, MsgFinish.X86_64.relative, Regs.get, ptr]
    rw [address, cursor.pc]
    rfl

private theorem list_layout (m : Mem) (p : Address) (body : List (BitVec 8)) (tag : BitVec 8)
    (small : body.length ≤ 27) :
    StoreBE.X86_64.ReadEq
      ((StoreBE.X86_64.writeBytes m (p + 10#64) body).write (p + 9#64) tag)
      (StoreBE.X86_64.writeBytes m (p + 9#64) (tag :: body)) := by
  have apart (i : Nat) (hi : i < body.length) : p + 9#64 ≠ p + 10#64 + BitVec.ofNat 64 i := by
    intro eq
    rw [BitVec.add_assoc] at eq
    have cancel := (BitVec.add_right_inj p).mp eq
    have eqNat := congrArg BitVec.toNat cancel
    have tooSmall : 10 + i < 2^64 := by omega
    have addNat : (10#64 + BitVec.ofNat 64 i).toNat = 10 + i := by
      rw [show 10#64 = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt tooSmall]
    rw [addNat] at eqNat
    change 9 = 10 + i at eqNat
    omega
  have right : p + 9#64 + 1#64 = p + 10#64 := by rw [BitVec.add_assoc]; rfl
  intro addr
  rw [StoreBE.X86_64.writeBytes, right]
  exact (StoreBE.X86_64.writeBytes_commute m (p + 10#64) (p + 9#64) body tag apart addr).symm

theorem finish_list {auth : Authority} {s t : Cpu} (entry : Entry auth s) (kind : requestType s ≠ 1#8)
    (cap : distanceCount s ≤ 3) (before : LoopCursor s t 37 (distanceCount s)) :
    ∃ u, Replay s.rip (continuation s) t
      [event s.rip 37, event s.rip 38, event s.rip 39, writeEvent s.rip 40 (prefixEnd s) 1,
       event s.rip 41, event s.rip 42, event s.rip 43] u ∧ FinishReady s u := by
  let body := distanceBody (distances s)
  have whole : encodedDistances s (distanceCount s) = body := by
    unfold encodedDistances body
    rw [← distance_list_len, List.take_length]
  have capacity : body.length ≤ 27 := by
    have len := distance_payload_bound (distances s)
    rw [distance_list_len] at len
    unfold body
    omega
  obtain ⟨move, c38⟩ := before.cursor.moveAt (j := 38) entry .rax .rbp 3 rfl rfl
  obtain ⟨sub, c39⟩ := c38.subAt (j := 39) entry .rax .r12 rfl rfl
  let a := movePC t .rax t.regs.rbp (sitePC s.rip 38)
  let b := arithmetic a .sub .rax a.regs.r12 (sitePC s.rip 39)
  have bCursor : Cursor s 39 b := c39
  have bValue : b.regs.rax = BitVec.ofNat 64 (1 + body.length) := by
    change t.regs.rbp - t.regs.r12 = _
    rw [before.place, before.header, whole, prefixEnd, BitVec.ofNat_add]
    have offset : source s + (BitVec.ofNat 64 10 + BitVec.ofNat 64 body.length) =
        BitVec.ofNat 64 (1 + body.length) + (source s + 9#64) := by
      rw [BitVec.ofNat_add]
      change source s + ((1#64 + 9#64) + BitVec.ofNat 64 body.length) = _
      ac_rfl
    rw [offset, BitVec.add_sub_cancel]
  obtain ⟨add, c40⟩ := bCursor.addTagAt entry
  let c := addTag b (sitePC s.rip 40)
  have cCursor : Cursor s 40 c := c40
  have tag : (c.getReg .b .rax).truncate 8 = listTag s := by
    have arg : b.getReg .d .rax = BitVec.ofNat 64 (1 + body.length) := by
      change Value.trunc .d b.regs.rax = _
      rw [bValue, truncate_small_d _ (by omega)]
    have amount : BitVec.ofNat 64 (1 + body.length) + (191 : Address) = BitVec.ofNat 64 (192 + body.length) := by
      rw [BitVec.add_comm, show (191 : Address) = BitVec.ofNat 64 191 from rfl, ← BitVec.ofNat_add, ← Nat.add_assoc]
    change (Value.trunc .b (Value.trunc .d (Flags.addResult .d (b.getReg .d .rax) 191))).truncate 8 = listTag s
    rw [arg]
    unfold Flags.addResult
    rw [amount, truncate_small_d _ (by omega), truncate_small_d _ (by omega), truncate_small_b _ (by omega)]
    unfold listTag body
    exact BitVec.setWidth_ofNat_of_le (by decide) _
  have ptr : c.regs.r12 = prefixEnd s := before.header
  obtain ⟨write, c41⟩ := cCursor.writeTagAt entry ptr tag
  obtain ⟨last, c42⟩ := c41.moveAt (j := 42) entry .rdx .rbp 3 rfl rfl
  obtain ⟨tagArg, c43⟩ := c42.moveImmAt (j := 43) entry .rsi 3 rfl rfl
  obtain ⟨state, c44⟩ := c43.moveAt (j := 44) entry .rdi .r15 3 rfl rfl
  have msg : messageType (requestType s) = 3#64 := by
    unfold messageType
    rw [if_neg (show requestType s ≠ (1 : BitVec 8) from kind)]
    rfl
  have descriptor : payloadBytes s = prefixBytes s ++ listTag s :: body := by
    unfold payloadBytes payload prefixBytes idBytes StoreBE.ethlibEncode listTag body
    rw [if_neg (show requestType s ≠ (1 : BitVec 8) from kind)]
  have size : (payloadBytes s).length = 10 + body.length := by
    rw [descriptor, List.length_append, prefix_size, List.length_cons]
    omega
  have bytes : SameTemp s (t.mem.write (prefixEnd s) (listTag s))
      (StoreBE.X86_64.writeBytes (spills s 6) (source s) (payloadBytes s)) := by
    rw [descriptor, writeBytes_append, prefix_size]
    intro p inside
    have base := before.memory p inside
    have ref := list_layout (StoreBE.X86_64.writeBytes (spills s 6) (source s) (prefixBytes s))
      (source s) body (listTag s) capacity p
    change (t.mem.write (prefixEnd s) (listTag s)).read p = _
    refine (?_ : (t.mem.write (prefixEnd s) (listTag s)).read p =
      ((normalizedDistances s (distanceCount s)).write (prefixEnd s) (listTag s)).read p).trans ?_
    · by_cases equal : p = prefixEnd s
      · subst p
        simp
      · rw [Mem.read_write_ne _ _ _ _ equal, Mem.read_write_ne _ _ _ _ equal]
        exact base
    · unfold normalizedDistances distanceStart prefixEnd
      rw [whole]
      exact ref
  refine ⟨_, move.append (sub.append (add.append (write.append (last.append (tagArg.append state))))),
    ⟨c44, before.sp, before.scratchReg, msg.symm, ?_, bytes⟩⟩
  rw [size, ← whole]
  exact before.place

def findnodeTrace (s : Cpu) : List Access :=
  [event s.rip 25, event s.rip 26, event s.rip 27] ++ distanceTrace s 0 (distanceCount s) ++
    [event s.rip 37, event s.rip 38, event s.rip 39, writeEvent s.rip 40 (prefixEnd s) 1,
      event s.rip 41, event s.rip 42, event s.rip 43]

theorem findnode_path {auth : Authority} {s t : Cpu} (callee : CheckedUInt) (entry : Entry auth s)
    (kind : requestType s ≠ 1#8) (before : Dispatch s t 25) :
    ∃ u, Replay s.rip (continuation s) t (findnodeTrace s) u ∧ FinishReady s u ∧
      (findnodeTrace s).length ≤ 247 ∧ TraceGranted auth s (findnodeTrace s) := by
  have bound := entry.distanceFits kind
  obtain ⟨a, start, atStart⟩ := prepare_loop entry before
  obtain ⟨b, body, atEnd, fuel, loopSafe⟩ := distance_loop callee entry 0 bound (by omega) atStart
  obtain ⟨u, finish, args⟩ := finish_list entry kind bound atEnd
  refine ⟨u, (start.append body).append finish, args, ?_, ?_⟩
  · simp only [findnodeTrace, List.length_append, List.length_cons, List.length_nil, Nat.sub_zero] at *
    omega
  · have first := grants_cons (grant_plain entry 25) (grants_cons (grant_plain entry 26)
      (grants_cons (grant_plain entry 27) (grants_nil _ _)))
    have last := grants_cons (grant_plain entry 37) (grants_cons (grant_plain entry 38)
      (grants_cons (grant_plain entry 39) (grants_cons (grant_temporary entry 40 9 1 (by decide))
        (grants_cons (grant_plain entry 41) (grants_cons (grant_plain entry 42)
          (grants_cons (grant_plain entry 43) (grants_nil _ _)))))))
    exact grants_append (grants_append first loopSafe) last

end Discv5.RequestMessage.X86_64
