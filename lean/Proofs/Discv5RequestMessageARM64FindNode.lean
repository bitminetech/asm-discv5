import Proofs.Discv5RequestMessageARM64Loop

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

def listTag (s : State) : BitVec 8 := BitVec.ofNat 8 (192 + (distanceBody (distances s)).length)

theorem list_tag_store {s t : State} (entry : Entry s) (cursor : Cursor s 44 t)
    (ptr : t.readReg64 (.gpr 21) = requestPrefixEnd s)
    (value : (t.readReg64 (.gpr 9)).truncate 8 = listTag s) :
    let u := (t.setMem (t.mem.write8 (requestPrefixEnd s) (listTag s))).setPC (sitePC s.pc 45)
    Replay s.pc (returnPC s) t [writeEvent s.pc 44 (requestPrefixEnd s) 1] u ∧ Cursor s 45 u := by
  have writable : t.mem.canWrite (t.readReg64 (.gpr 21) + 0#64) 1 = true := by
    rw [BitVec.add_zero, ptr]
    exact temp_grant entry cursor.mem 9 1 (by decide)
  have step : (program s.pc).evalInst instructions[44]! t =
      (t.setMem (t.mem.write8 (requestPrefixEnd s) (listTag s))).setPC (sitePC s.pc 45) := by
    change (if !(t.mem.canWrite (t.readReg64 (.gpr 21) + 0#64) 1) then _ else _) = _
    rw [writable]
    change (t.setMem (t.mem.write8 (t.readReg64 (.gpr 21) + 0#64) ((t.readReg64 (.gpr 9)).truncate 8))).setPC
        (t.pc + 4#64) = _
    rw [BitVec.add_zero, ptr, value, cursor.pc, site_add _ 44 45 _ rfl]
  have event : observe t instructions[44]! = writeEvent s.pc 44 (requestPrefixEnd s) 1 := by
    change (⟨t.pc, none, some (t.readReg64 (.gpr 21) + 0#64, 1)⟩ : Access) = _
    rw [BitVec.add_zero, ptr, cursor.pc]
    rfl
  refine ⟨cursor.instruction entry step event, rfl, cursor.live, ?_, cursor.sp, cursor.frame.trans ⟨rfl, fun _ _ => rfl⟩⟩
  change MemFrame s (t.mem.writeBytes (requestPrefixEnd s) [listTag s])
  apply cursor.mem.writeBytes
  intro i hi
  exact .inr (.inr (.inl (temporary_point entry 9 1 i (by decide) hi)))

private theorem list_store_order (m : Memory) (p : Address) (body : List (BitVec 8)) (tag : BitVec 8)
    (small : body.length ≤ 27) :
    (m.writeBytes (p + 10#64) body).write8 (p + 9#64) tag =
      m.writeBytes (p + 9#64) (tag :: body) := by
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
  rw [← StoreBE.ARM64.writeBytes_commute_patch m (p + 10#64) (p + 9#64) body tag apart]
  rw [Memory.writeBytes]
  rw [BitVec.add_assoc]
  rfl

private theorem final_list_memory (s : State) (kind : requestType s ≠ 1#8) (cap : distanceCount s ≤ 3) :
    ((afterStoreMemory s).writeBytes (distanceStart s) (distanceBody (distances s))).write8
      (requestPrefixEnd s) (listTag s) = payloadMemory s := by
  have size : (distanceBody (distances s)).length ≤ 27 := by
    have := distance_payload_bound (distances s)
    rw [distance_list_len] at this
    omega
  have order := list_store_order (afterStoreMemory s) (source s) (distanceBody (distances s)) (listTag s) size
  unfold payloadMemory
  have payloadEq : payload (requestIdValue s) (requestType s) (sequence s) (distances s) =
      (136#8 :: idBytes s) ++ (listTag s :: distanceBody (distances s)) := by
    unfold payload idBytes StoreBE.ethlibEncode listTag
    rw [if_neg (show requestType s ≠ (1 : BitVec 8) from kind)]
  rw [payloadEq, Discv5.Copy.ARM64.writeBytes_append]
  have preLen : (136#8 :: idBytes s).length = 9 := by simp [idBytes]
  rw [preLen]
  have dataEq : (spilled s).writeBytes (source s) (136#8 :: idBytes s) = afterStoreMemory s := by
    unfold afterStoreMemory initialPrefix
    rw [Memory.writeBytes]
    rfl
  rw [dataEq]
  exact order

theorem finish_list {s u : State} (entry : Entry s) (kind : requestType s ≠ 1#8)
    (cap : distanceCount s ≤ 3) (before : LoopCursor s u 41 (distanceCount s)) :
    ∃ t, Replay s.pc (returnPC s) u
      [plain s.pc 41, plain s.pc 42, plain s.pc 43, writeEvent s.pc 44 (requestPrefixEnd s) 1,
       plain s.pc 45, plain s.pc 46] t ∧ FinishArgs s t := by
  let data := distanceBody (distances s)
  have whole : encodedDistances s (distanceCount s) = data := by
    unfold encodedDistances data
    rw [← distance_list_len, List.take_length]
  have pointer : u.readReg64 (.gpr 20) = source s + BitVec.ofNat 64 (10 + data.length) := by
    rw [← whole]
    exact before.nextPtr
  obtain ⟨sub, c42⟩ := before.cursor.subRegsAt (j := 42) entry 9 20 21 (by decide) rfl rfl
  let v := writeAt u 9 (u.readReg64 (.gpr 20) - u.readReg64 (.gpr 21)) (sitePC s.pc 42)
  have c42' : Cursor s 42 v := c42
  have effect : (program s.pc).evalInst instructions[42]! v =
    writeAt v 9 (v.readReg64 (.gpr 9) - 1#64) (sitePC s.pc 43) := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.addSubImm .W64 .SUB (.gpr 9) (.gpr 9) 1 false) v = _
    rw [Discv5.Action.ARM64.sub_imm]
    change writeAt v 9 _ (v.pc + 4#64) = _
    rw [c42'.pc, site_add _ 42 43 _ rfl]
    rfl
  obtain ⟨decrement, c43⟩ := c42'.write (j := 43) entry 9 _ (by decide) effect
    (congrArg (fun pc => (⟨pc, none, none⟩ : Access)) c42'.pc)
  let w := writeAt v 9 (v.readReg64 (.gpr 9) - 1#64) (sitePC s.pc 43)
  have c43' : Cursor s 43 w := c43
  obtain ⟨add, c44⟩ := c43'.addAt (j := 44) entry 9 9 192 (by decide) (by decide) rfl rfl
  let x := writeAt w 9 (w.readReg64 (.gpr 9) + 192#64) (sitePC s.pc 44)
  have c44' : Cursor s 44 x := c44
  have hdr : x.readReg64 (.gpr 21) = requestPrefixEnd s :=
    (write_other _ 9 21 _ _ (by decide)).trans ((write_other _ 9 21 _ _ (by decide)).trans
      ((write_other _ 9 21 _ _ (by decide)).trans before.headerPtr))
  have arithmetic :
      source s + BitVec.ofNat 64 (10 + data.length) - requestPrefixEnd s - 1#64 + 192#64 =
        BitVec.ofNat 64 (192 + data.length) := by
    unfold requestPrefixEnd
    simp only [BitVec.ofNat_add]
    change source s + (10#64 + BitVec.ofNat 64 data.length) - (source s + 9#64) - 1#64 + 192#64 =
      192#64 + BitVec.ofNat 64 data.length
    have reindex : source s + (10#64 + BitVec.ofNat 64 data.length) =
        (BitVec.ofNat 64 data.length + 1#64) + (source s + 9#64) := by
      change source s + ((1#64 + 9#64) + BitVec.ofNat 64 data.length) = _
      ac_rfl
    rw [reindex, BitVec.add_sub_cancel, BitVec.add_sub_cancel, BitVec.add_comm]
  have tag : (x.readReg64 (.gpr 9)).truncate 8 = listTag s := by
    change ((writeAt w 9 _ _).readReg64 (.gpr 9)).truncate 8 = _
    rw [write_same _ 9 _ _ (by decide), show w.readReg64 (.gpr 9) = v.readReg64 (.gpr 9) - 1#64 from
      write_same _ 9 _ _ (by decide), show v.readReg64 (.gpr 9) = u.readReg64 (.gpr 20) - u.readReg64 (.gpr 21) from
      write_same _ 9 _ _ (by decide), pointer, before.headerPtr, arithmetic]
    unfold listTag data
    exact BitVec.setWidth_ofNat_of_le (by decide) _
  obtain ⟨write, c45⟩ := list_tag_store entry c44' hdr tag
  obtain ⟨move, c46⟩ := c45.moveAt (j := 46) entry 2 20 (by decide) (by decide) rfl rfl
  obtain ⟨arg, c47⟩ := c46.constantAt (j := 47) entry 1 3 (by decide) (by decide) rfl rfl
  have payloadLen : (payload (requestIdValue s) (requestType s) (sequence s) (distances s)).length = 10 + data.length := by
    unfold payload data
    rw [if_neg (show requestType s ≠ (1 : BitVec 8) from kind)]
    simp only [List.length_append, List.length_cons, List.length_map, Vector.length_toList]
    omega
  have msg : messageType (requestType s) = 3#64 := by
    unfold messageType
    rw [if_neg (show requestType s ≠ (1 : BitVec 8) from kind)]
    rfl
  have same (r : BitVec 5) (diff : r ≠ 9#5) : x.readReg64 (.gpr r) = u.readReg64 (.gpr r) :=
    (write_other w 9 r _ (sitePC s.pc 44) diff).trans
      ((write_other v 9 r _ (sitePC s.pc 43) diff).trans (write_other u 9 r _ (sitePC s.pc 42) diff))
  refine ⟨_, sub.append (decrement.append (add.append (write.append (move.append arg)))), ⟨c47, ?_, ?_, ?_, ?_⟩⟩
  · exact (write_other _ 1 28 _ _ (by decide)).trans ((write_other _ 2 28 _ _ (by decide)).trans
      ((same 28 (by decide)).trans before.scratchReg))
  · rw [msg]
    exact write_same _ 1 _ _ (by decide)
  · rw [payloadLen]
    exact (write_other _ 1 2 _ _ (by decide)).trans ((write_same _ 2 _ _ (by decide)).trans
      ((same 20 (by decide)).trans pointer))
  · change (x.mem.write8 (requestPrefixEnd s) (listTag s)) = _
    have m : x.mem = (afterStoreMemory s).writeBytes (distanceStart s) (encodedDistances s (distanceCount s)) :=
      before.contents
    rw [m, whole]
    exact final_list_memory s kind cap

theorem findnode_path {s u : State} (callee : CheckedUInt) (entry : Entry s) (kind : requestType s ≠ 1#8)
    (before : Dispatch s u 28) :
    ∃ t, Replay s.pc (returnPC s) u (findnodeTrace s) t ∧ FinishArgs s t ∧ (findnodeTrace s).length ≤ 177 ∧ TraceGranted s (findnodeTrace s) := by
  have cap := entry.distanceFits kind
  obtain ⟨a, start, atStart⟩ := prepare_loop entry before
  obtain ⟨b, trace, atEnd, bounded, loopSafe⟩ := distance_loop callee entry 0 cap (by omega) atStart
  obtain ⟨t, finish, args⟩ := finish_list entry kind cap atEnd
  refine ⟨t, ?_, args, ?_, ?_⟩
  · simpa only [findnodeTrace, List.append_assoc, Nat.sub_zero] using start.append (trace.append finish)
  · simp only [findnodeTrace, List.length_append, List.length_cons, List.length_nil, Nat.sub_zero] at *
    omega
  · have startSafe := grants_cons (grant_plain entry 28) (grants_cons (grant_plain entry 29)
      (grants_cons (grant_plain entry 30) (grants_nil _)))
    have endSafe := grants_cons (grant_plain entry 41) (grants_cons (grant_plain entry 42)
      (grants_cons (grant_plain entry 43) (grants_cons (grant_temp entry 44 9 1 (by decide))
        (grants_cons (grant_plain entry 45) (grants_cons (grant_plain entry 46) (grants_nil _))))))
    simpa only [findnodeTrace, Nat.sub_zero] using grants_append (grants_append startSafe loopSafe) endSafe

end Discv5.RequestMessage.ARM64
