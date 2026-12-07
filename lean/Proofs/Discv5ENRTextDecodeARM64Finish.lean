import Proofs.Discv5ENRTextDecodeARM64Emit
import Proofs.Discv5ENRTextDecodeARM64PadReference

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

def recordTrace (s : State) (n : Nat) : List Access :=
  [plain s.pc 312, write s.pc 316 (record s + 8#64) 8 24,
    plain s.pc 320, plain s.pc 324, write s.pc 328 (record s + 16#64) 8 (BitVec.ofNat 64 n),
    plain s.pc 332, plain s.pc 336]

theorem output_span {s : State} (entry : Entry s) {off width : Nat}
    (inside : off + width ≤ (recordRegion s).size) :
    Span (recordRegion s) (record s + BitVec.ofNat 64 off) width := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_member entry.outputExtent (by omega)

private theorem metadata_permissions (m : Memory) (dst : Address) (bytes : List (BitVec 8))
    (a : Address) (width : Nat) :
    (m.writeBytes dst bytes).canWrite a width = m.canWrite a width :=
  Discv5.Copy.ARM64.writeBytes_allPerm m dst a bytes _ width

theorem finish_record {s u : State} (entry : Entry s) (start : Cursor s.pc 78 u)
    (bytes : List (BitVec 8)) (valid : result s = .decoded bytes)
    (preserve : Preserves s u) (inRecord : reg u 1 = record s)
    (atEnd : reg u 4 = record s + 24#64 + BitVec.ofNat 64 bytes.length)
    (memory : u.mem = s.mem.writeBytes (record s + 24#64) bytes) :
    ∃ t, Retires s.pc u (recordTrace s bytes.length) t ∧ t.pc = link s ∧
      reg t 0 = 0#64 ∧ t.mem = returnedMemory s := by
  let base := s.pc
  let a := set u 9 24 (sitePC base 79)
  obtain ⟨ra,ca⟩ := step_78 start
  have a9 : reg a 9 = 24#64 := reg_set_same _ _ _ _ (by decide)
  have a1 : reg a 1 = record s :=
    (reg_set_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans inRecord
  have allow1 : a.mem.canWrite (record s + 8#64) 8 = true := by
    rw [show a.mem = u.mem from rfl,memory,metadata_permissions]
    exact entry.offsetWritable bytes valid
  have img1 := image_after_word ca.loaded entry.codeExtent (recordRegion s) entry.codeSeparate (reg a 9)
    (output_span entry (off := 8) (width := 8) (by change _ ≤ max 24 (size s).toNat; omega))
  obtain ⟨rb,cb⟩ := word_store ca (j := 80) 8#64 rfl rfl (record s + 8#64) (by rw [a1]) allow1 img1
  rw [a9] at rb cb
  let b := (a.setMem (a.mem.write64 (record s+8#64) 24)).setPC (sitePC base 80)
  let c := set b 9 (reg b 1 + 24#64) (sitePC base 81)
  obtain ⟨rc,cc⟩ := step_80 cb
  let d := set c 9 (reg c 4 - reg c 9) (sitePC base 82)
  obtain ⟨rd,cd⟩ := step_81 cc
  have d1 : reg d 1 = record s := by
    dsimp only [d,c,b]
    simpa (discharger := decide) only [reg_pc,reg_mem,reg_set_other] using a1
  have d9 : reg d 9 = BitVec.ofNat 64 bytes.length := by
    dsimp only [d,c,b,a]
    simp (discharger := decide) only [reg_pc,reg_mem,reg_set_other,reg_set_same,atEnd,inRecord]
    rw [BitVec.add_comm _ (BitVec.ofNat 64 bytes.length),BitVec.add_sub_cancel]
  have allow2 : d.mem.canWrite (record s + 16#64) 8 = true := by
    change (u.mem.write64 (record s+8#64) 24).canWrite _ _ = _
    rw [word_as_bytes,metadata_permissions,memory,metadata_permissions]
    exact entry.countWritable bytes valid
  have img2 := image_after_word cd.loaded entry.codeExtent (recordRegion s) entry.codeSeparate (reg d 9)
    (output_span entry (off := 16) (width := 8) (by change _ ≤ max 24 (size s).toNat; omega))
  obtain ⟨re,ce⟩ := word_store cd (j := 83) 16#64 rfl rfl (record s + 16#64) (by change reg d 1 + 16#64 = _; rw [d1]) allow2 img2
  change Retires s.pc d [write s.pc 328 (record s+16#64) 8 (reg d 9)]
    ((d.setMem (d.mem.write64 (record s+16#64) (reg d 9))).setPC (sitePC base 83)) at re
  change Cursor base 83 ((d.setMem (d.mem.write64 (record s+16#64) (reg d 9))).setPC (sitePC base 83)) at ce
  rw [d9] at re ce
  let e := (d.setMem (d.mem.write64 (record s+16#64) (BitVec.ofNat 64 bytes.length))).setPC (sitePC base 83)
  let f := set e 0 0 (sitePC base 84)
  obtain ⟨rf,cf⟩ := step_83 ce
  have run := ra.trans (rb.trans (rc.trans (rd.trans (re.trans rf))))
  have lr := (preserve.trans run.preserves).link
  have ret := return_step cf
  refine ⟨f.setPC (link f),?_,lr,?_,?_⟩
  · exact run.trans ret
  · exact reg_set_same e 0 0 _ (by decide)
  · change (u.mem.write64 (record s+8#64) 24).write64 (record s+16#64) (BitVec.ofNat 64 bytes.length) = _
    rw [memory,returnedMemory,valid]


def trace (s : State) : List Access :=
  entryTrace s ++
  if headerGood s then validationTrace s.pc (bodyStart s) (bodyBytes s) ++
    match (bodyBytes s).mapM alphabet with
    | none => [plain s.pc 336]
    | some sextets => padTrace s.pc s.mem (bodyStart s) (bodyCount s) ++
      if padAllows s.mem (bodyStart s) (bodyCount s) then
        capacityTrace s ++
          if room s then
            emitTrace s.pc (bodyStart s) (record s+24#64) 0 0 (bodyBytes s) sextets ++
              recordTrace s (groups sextets).length
          else [plain s.pc 336]
      else [plain s.pc 336]
  else [plain s.pc 336]

theorem body_span {s : State} (entry : Entry s) (_good : headerGood s) :
    Span (textRegion s) (bodyStart s) (bodyCount s) := by
  intro k hk
  unfold bodyStart
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply textBody_span entry
  unfold bodyCount at hk
  omega

private theorem returning {s u : State}
    (start : Cursor s.pc 84 u) (preserve : Preserves s u) :
    ∃ t, Retires s.pc u [plain s.pc 336] t ∧ t.pc = link s ∧ reg t 0 = reg u 0 ∧ t.mem = u.mem := by
  exact ⟨u.setPC (link u),return_step start,preserve.link,rfl,rfl⟩

theorem replay {s : State} (entry : Entry s) :
    ∃ t, Retires s.pc s (trace s) t ∧ t.pc = link s ∧
      reg t 0 = (result s).status ∧ t.mem = returnedMemory s := by
  obtain ⟨a,ra,ca,am,a0,a1,args⟩ := enter entry
  by_cases header : headerGood s
  case neg =>
    rw [if_neg header] at ca
    obtain ⟨t,tail,pc,out,mem⟩ := returning ca ra.preserves
    have invalid : result s = .invalidText := by rw [outcome,if_neg header]
    refine ⟨t,?_,pc,?_,?_⟩
    · simpa only [trace,if_neg header] using ra.trans tail
    · rw [invalid]
      exact out.trans a0
    · rw [returnedMemory,invalid]
      exact mem.trans am
  rw [if_pos header] at ca
  obtain ⟨a2,a3,a10⟩ := args header
  obtain ⟨b,rb,cb,bm,b0,b1,b2,b3⟩ := validate_all (bodyCount s) ca (by have := body_bound entry; omega)
    a2 a3 a10 (by rw [am]; exact body_readable entry)
  change Retires s.pc a (validationTrace s.pc (bodyStart s) (readBytes a.mem (bodyStart s) (bodyCount s))) b at rb
  rw [am] at rb cb
  cases parsed : (bodyBytes s).mapM alphabet with
  | none =>
    have cb84 : Cursor s.pc 84 b := by
      change Cursor s.pc (if ((bodyBytes s).mapM alphabet).isSome then 85 else 84) b at cb
      simpa [parsed] using cb
    obtain ⟨t,tail,pc,out,mem⟩ := returning cb84 (ra.trans rb).preserves
    have invalid : result s = .invalidText := by rw [outcome,if_pos header,parsed]
    refine ⟨t,?_,pc,?_,?_⟩
    · simpa only [trace,if_pos header,parsed] using ra.trans (rb.trans tail)
    · rw [invalid]
      exact out.trans (b0.trans a0)
    · rw [returnedMemory,invalid]
      exact mem.trans (bm.trans am)
  | some sextets =>
    have cb85 : Cursor s.pc 85 b := by
      change Cursor s.pc (if ((bodyBytes s).mapM alphabet).isSome then 85 else 84) b at cb
      simpa [parsed] using cb
    have bmem : b.mem = s.mem := bm.trans am
    obtain ⟨pad, padRun, padCursor, padFrame⟩ := pad_replay cb85 (bodyCount s)
      (by have := body_bound entry; omega) b2 b3 (by rw [bmem]; exact body_readable entry)
    rw [bmem] at padRun padCursor
    have checked := ra.trans (rb.trans padRun)
    by_cases padOK : padAllows s.mem (bodyStart s) (bodyCount s)
    case neg =>
      rw [if_neg padOK] at padCursor
      obtain ⟨t, tail, pc, out, mem⟩ := returning padCursor checked.preserves
      have invalid : result s = .invalidText := by rw [outcome, if_pos header, parsed]; simp [padOK]
      refine ⟨t, ?_, pc, ?_, ?_⟩
      · simpa [trace, header, parsed, padOK, List.append_assoc] using checked.trans tail
      · rw [invalid]
        exact out.trans ((padFrame.args 0).trans (b0.trans a0))
      · rw [returnedMemory, invalid]
        exact mem.trans (padFrame.memory.trans bmem)
    rw [if_pos padOK] at padCursor
    obtain ⟨c,rc,cc,cm,c0,c1,c2,c3,cArgs⟩ := check_capacity entry padCursor
      (padFrame.memory.trans bmem) ((padFrame.args 1).trans (b1.trans a1))
      ((padFrame.args 2).trans b2) ((padFrame.args 3).trans b3)
    by_cases capacity : room s
    case neg =>
      rw [if_neg capacity] at cc c0
      obtain ⟨t,tail,pc,out,mem⟩ := returning cc (checked.trans rc).preserves
      have failure : result s = .smallBuffer := by
        simp only [outcome, if_pos header, parsed]
        change (if padAllows s.mem (bodyStart s) (bodyCount s) then
          if room s then Result.decoded (groups sextets) else .smallBuffer else .invalidText) = _
        rw [if_pos padOK, if_neg capacity]
      refine ⟨t,?_,pc,?_,?_⟩
      · simpa [trace, header, parsed, padOK, capacity, List.append_assoc] using checked.trans (rc.trans tail)
      · rw [failure]
        exact out.trans c0
      · rw [returnedMemory,failure]
        exact mem.trans cm
    rw [if_pos capacity] at cc
    obtain ⟨c4,c5,c6⟩ := cArgs capacity
    have written : result s = .decoded (groups sextets) := by
      simp only [outcome, if_pos header, parsed]
      change (if padAllows s.mem (bodyStart s) (bodyCount s) then
        if room s then Result.decoded (groups sextets) else .smallBuffer else .invalidText) = _
      rw [if_pos padOK, if_pos capacity]
    have outputFit : 24 + (groups sextets).length ≤ (recordRegion s).size := by
      change 24 + (groups sextets).length ≤ max 24 (size s).toNat
      rw [groups_length,map_alphabet_length parsed]
      unfold bodyBytes
      rw [Discv5.Copy.ARM64.readBytes_length]
      exact Nat.le_trans capacity (Nat.le_max_right _ _)
    have output : Span (recordRegion s) (record s + 24#64) (stream 0 0 sextets).length := by
      rw [stream_groups]
      exact output_span entry outputFit
    have countSmall : bodyCount s < 2^64 := by have := body_bound entry; omega
    have bodyEq : readBytes c.mem (bodyStart s) (bodyCount s) = bodyBytes s := by rw [cm]; rfl
    have readPerm (j : Nat) (inside : j < bodyCount s) :
        c.mem.canRead (bodyStart s + BitVec.ofNat 64 j) 1 = true := cm.symm ▸ body_readable entry j inside
    have writePerm (j : Nat) (inside : j < (stream 0 0 sextets).length) :
        c.mem.canWrite (record s + 24#64 + BitVec.ofNat 64 j) 1 = true := by
      rw [stream_groups] at inside
      rw [cm,BitVec.add_assoc,← BitVec.ofNat_add]
      exact entry.recordWritable _ written j inside
    obtain ⟨d,rd,cd,_,d1,d4,dm⟩ := emit_all entry.codeExtent entry.codeSeparate entry.inputSeparate
      (bodyCount s) c (bodyStart s) (record s+24#64) 0 0 sextets cc countSmall (by decide)
      c2 c3 c4 c5 c6 (bodyEq.symm ▸ parsed) (body_span entry header) output readPerm writePerm
    rw [bodyEq] at rd
    rw [stream_groups] at d4 dm
    have pres := (checked.trans (rc.trans rd)).preserves
    obtain ⟨t,tail,pc,last,mem⟩ := finish_record entry cd (groups sextets) written pres (d1.trans c1) d4 (by rwa [cm] at dm)
    refine ⟨t,?_,pc,?_,mem⟩
    · simpa only [trace,if_pos header,parsed,if_pos padOK,if_pos capacity,List.append_assoc] using
        checked.trans (rc.trans (rd.trans tail))
    · rw [written]
      exact last

end Discv5.ENRTextDecode.ARM64
