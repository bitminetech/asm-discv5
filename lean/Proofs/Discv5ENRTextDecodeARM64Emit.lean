import Proofs.Discv5ENRTextDecodeARM64Capacity

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

def roundTrace (base src dst : Address) (byte : BitVec 8) (acc : BitVec 64) (held : Nat) : List Access :=
  [plain base 200, read base 204 src 1, plain base 208] ++ decodingClassTrace base byte ++
    plainTrace base [280,284,288,292] ++
    if held + 6 < 8 then [] else
      plainTrace base [296,300] ++ [write base 304 dst 1 ((acc >>> (held + 6 - 8)).truncate 8 |>.zeroExtend 64),
        plain base 308]

def emitTrace (base src dst : Address) (acc : BitVec 64) (held : Nat) :
    List (BitVec 8) → List (BitVec 6) → List Access
  | byte :: bytes, digit :: digits =>
    let value := push acc digit
    let bits := held + 6
    roundTrace base src dst byte value held ++
      if bits < 8 then emitTrace base (src + 1#64) dst value bits bytes digits
      else emitTrace base (src + 1#64) (dst + 1#64) value (bits - 8) bytes digits
  | _, _ => [plain base 200]

theorem step50 {base : Address} {s : State} (start : Cursor base 50 s) (nonzero : reg s 3 ≠ 0#64) :
    Retires base s [plain base 200] (s.setPC (sitePC base 51)) ∧ Cursor base 51 (s.setPC (sitePC base 51)) := by
  refine ⟨jumped start _ rfl ?_, ⟨start.loaded,start.running,rfl⟩⟩
  change (if (reg s 3 == 0#64) then s.setPC (s.pc + 112#64) else s.setPC (s.pc + 4#64)) = _
  simp only [beq_iff_eq,if_neg nonzero,start.pc]
  exact congrArg s.setPC (site_add base 50 51 4#64 rfl)

theorem step50_done {base : Address} {s : State} (start : Cursor base 50 s) (zero : reg s 3 = 0#64) :
    Retires base s [plain base 200] (s.setPC (sitePC base 78)) ∧ Cursor base 78 (s.setPC (sitePC base 78)) := by
  refine ⟨jumped start _ rfl ?_, ⟨start.loaded,start.running,rfl⟩⟩
  change (if (reg s 3 == 0#64) then s.setPC (s.pc + 112#64) else s.setPC (s.pc + 4#64)) = _
  simp only [zero,beq_self_eq_true,if_true,start.pc]
  exact congrArg s.setPC (site_add base 50 78 112#64 rfl)

theorem step77 {base : Address} {s : State} (start : Cursor base 77 s) :
    Retires base s [plain base 308] (s.setPC (sitePC base 50)) ∧ Cursor base 50 (s.setPC (sitePC base 50)) := by
  refine ⟨jumped start _ rfl ?_, ⟨start.loaded,start.running,rfl⟩⟩
  change s.setPC (s.pc + (-108#64)) = _
  rw [start.pc]
  exact congrArg s.setPC (site_add base 77 50 (-108#64) rfl)

structure EmitFrame (s t : State) (src dst next count value held : Address) (bytes : List (BitVec 8)) : Prop where
  status : reg t 0 = reg s 0
  record : reg t 1 = reg s 1
  source : reg t 2 = src
  remaining : reg t 3 = count
  output : reg t 4 = next
  accumulator : reg t 5 = value
  bits : reg t 6 = held
  memory : t.mem = s.mem.writeBytes dst bytes

theorem emit_round {base src dst : Address} {s : State} {byte : BitVec 8} {digit : BitVec 6}
    (start : Cursor base 50 s) (count : Address) (nonzero : count ≠ 0#64) (acc : Address) (held : Nat)
    (small : held < 8) (atSource : reg s 2 = src) (atCount : reg s 3 = count)
    (atDst : reg s 4 = dst) (atAcc : reg s 5 = acc) (atHeld : reg s 6 = BitVec.ofNat 64 held)
    (readable : s.mem.canRead src 1 = true) (data : s.mem.read8 src = byte)
    (valid : alphabet byte = some digit)
    (output : Region) (codeExtent : (⟨base,416⟩ : Region).Valid)
    (separate : (⟨base,416⟩ : Region).Disjoint output)
    (loan : 8 ≤ held + 6 → output.Contains dst ∧ s.mem.canWrite dst 1 = true) :
    let value := push acc digit
    ∃ t, Retires base s (roundTrace base src dst byte value held) t ∧ Cursor base 50 t ∧
      (if held + 6 < 8 then
        EmitFrame s t (src + 1#64) dst dst (count-1#64) value (BitVec.ofNat 64 (held+6)) []
      else
        EmitFrame s t (src + 1#64) dst (dst + 1#64) (count-1#64) value (BitVec.ofNat 64 (held+6-8))
          [(value >>> (held+6-8)).truncate 8]) := by
  let a := s.setPC (sitePC base 51)
  obtain ⟨ra, ca⟩ := step50 start (atCount ▸ nonzero)
  let b := set (a.writeReg64 .x2 (src + 1#64)) 10 (byte.zeroExtend 64) (sitePC base 52)
  obtain ⟨rb, cb⟩ := decode_load ca src atSource readable
  rw [show a.mem.read8 src = byte from data] at rb cb
  let c := set b 3 (reg b 3 - 1#64) (sitePC base 53)
  obtain ⟨rc, cc⟩ := step_52 cb
  have byteC : reg c 10 = byte.zeroExtend 64 := by
    dsimp only [c,b]
    simp (discharger := decide) only [reg_set_same,reg_set_other]
  obtain ⟨d, rd, cd, dm, d11, d0,d1,d2,d3,d4,d5,d6⟩ := decode_class cc byte byteC digit valid
  have frame : EmitFrame s d (src+1#64) dst dst (count-1#64) acc (BitVec.ofNat 64 held) [] := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,dm⟩
    · rw [d0]
      simp (discharger := decide) only [reg_set_other,reg_written,reg_pc,if_false]
      rfl
    · rw [d1]
      simp (discharger := decide) only [reg_set_other,reg_written,reg_pc,if_false]
      rfl
    · rw [d2]
      simp (discharger := decide) only [reg_set_other,reg_written,reg_pc,if_true]
      rfl
    · rw [d3]
      simp (discharger := decide) only [reg_set_same,reg_set_other,reg_written,reg_pc,if_false,atCount]
      rfl
    · rw [d4]
      simp (discharger := decide) only [reg_set_other,reg_written,reg_pc,if_false,atDst]
      rfl
    · rw [d5]
      simp (discharger := decide) only [reg_set_other,reg_written,reg_pc,if_false,atAcc]
      rfl
    · rw [d6]
      simp (discharger := decide) only [reg_set_other,reg_written,reg_pc,if_false,atHeld]
      rfl
  let value := push acc digit
  let x := set d 5 value (sitePC base 71)
  have valueEq : reg d 11 ||| (reg d 5 <<< 6) = value := by
    rw [d11,frame.accumulator,BitVec.or_comm]
    rfl
  obtain ⟨rx,cx⟩ := step_70 cd
  rw [valueEq] at rx cx
  let y := set x 6 (BitVec.ofNat 64 (held+6)) (sitePC base 72)
  obtain ⟨ry,cy⟩ := step_71 cx
  have bitsX : reg x 6 + 6#64 = BitVec.ofNat 64 (held+6) := by
    rw [reg_set_other _ _ _ _ _ (by decide) (by decide) (by decide),frame.bits,BitVec.ofNat_add]
  rw [bitsX] at ry cy
  let z := (y.setPState (AddWithCarry64 (reg y 6) (~~~(8#64)) true).2).setPC (sitePC base 73)
  obtain ⟨rz,cz⟩ := step_72 cy
  have choose : ConditionHolds .CC z.pstate = decide (held+6 < 8) := by
    change ConditionHolds .CC (AddWithCarry64 (reg y 6) (~~~(8#64)) true).2 = _
    rw [compare_cc64,reg_set_same _ _ _ _ (by decide),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show held+6 < 2^64 by omega)]
    rfl
  have chain := ra.trans (rb.trans (rc.trans (rd.trans (rx.trans (ry.trans rz)))))
  have z0 : reg z 0 = reg s 0 := by
    dsimp only [z,y,x]
    simpa (discharger := decide) only [reg_flags,reg_pc,reg_set_other] using frame.status
  have z1 : reg z 1 = reg s 1 := by
    dsimp only [z,y,x]
    simpa (discharger := decide) only [reg_flags,reg_pc,reg_set_other] using frame.record
  have z2 : reg z 2 = src + 1#64 := by
    dsimp only [z,y,x]
    simpa (discharger := decide) only [reg_flags,reg_pc,reg_set_other] using frame.source
  have z3 : reg z 3 = count - 1#64 := by
    dsimp only [z,y,x]
    simpa (discharger := decide) only [reg_flags,reg_pc,reg_set_other] using frame.remaining
  have z4 : reg z 4 = dst := by
    dsimp only [z,y,x]
    simpa (discharger := decide) only [reg_flags,reg_pc,reg_set_other] using frame.output
  have z5 : reg z 5 = value := by
    dsimp only [z,y,x]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_other,reg_set_same]
  have z6 : reg z 6 = BitVec.ofNat 64 (held+6) := by
    dsimp only [z,y]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_same]
  have zm : z.mem = s.mem := dm
  by_cases low : held + 6 < 8
  · have take : ConditionHolds .CC z.pstate = true := by rw [choose,decide_eq_true low]
    obtain ⟨rt,ct⟩ := branch cz 50 74 .CC (-92) rfl rfl rfl true take
    refine ⟨z.setPC (sitePC base 50), ?_, ct, ?_⟩
    · simpa only [roundTrace,plainTrace,List.map_cons,List.map_nil,if_pos low,List.append_nil,List.append_assoc] using chain.trans rt
    · rw [if_pos low]
      exact ⟨z0,z1,z2,z3,z4,z5,z6,zm⟩
  have take : ConditionHolds .CC z.pstate = false := by rw [choose,decide_eq_false low]
  let q := z.setPC (sitePC base 74)
  obtain ⟨rq,cq⟩ := branch cz 50 74 .CC (-92) rfl rfl rfl false take
  let p := set q 6 (BitVec.ofNat 64 (held+6-8)) (sitePC base 75)
  obtain ⟨rp,cp⟩ := step_74 cq
  have pBits : reg q 6 - 8#64 = BitVec.ofNat 64 (held+6-8) := by
    change reg z 6 - 8#64 = _
    rw [z6, show held+6 = held+6-8+8 by omega, BitVec.ofNat_add]
    -- The right hand side still uses the original subtraction.
    have h : held + 6 - 8 + 8 - 8 = held + 6 - 8 := by omega
    rw [BitVec.add_sub_cancel,h]
  change Retires base q [plain base 296] (set q 6 (reg q 6 - 8#64) (sitePC base 75)) at rp
  change Cursor base 75 (set q 6 (reg q 6 - 8#64) (sitePC base 75)) at cp
  rw [pBits] at rp cp
  have shiftValue : reg p 5 >>> ((reg p 6).toNat % 64) = value >>> (held+6-8) := by
    dsimp only [p,q]
    simp (discharger := decide) only [reg_set_other,reg_set_same,reg_pc,z5,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show held+6-8 < 2^64 by omega), Nat.mod_eq_of_lt (show held+6-8 < 64 by omega)]
  let w := set p 10 (value >>> (held+6-8)) (sitePC base 76)
  obtain ⟨rw0,cw⟩ := step_75 cp
  rw [shiftValue] at rw0 cw
  obtain ⟨inside,writable⟩ := loan (by omega)
  have atOut : reg w 4 = dst := by
    dsimp only [w,p,q]
    simpa (discharger := decide) only [reg_set_other,reg_pc] using z4
  let emitted := (value >>> (held+6-8)).truncate 8
  have bOut : (reg w 10).truncate 8 = emitted := by
    dsimp only [w,emitted]
    rw [reg_set_same _ _ _ _ (by decide)]
  have loadOut : ImageLoaded base (w.mem.write8 dst ((reg w 10).truncate 8)) :=
    image_after_byte cw.loaded codeExtent output separate _ inside
  obtain ⟨rs,cs⟩ := byte_store cw dst atOut (show w.mem.canWrite dst 1 = true from zm.symm ▸ writable) loadOut
  rw [bOut] at rs cs
  obtain ⟨rt,ct⟩ := step77 cs
  refine ⟨(set (w.setMem (w.mem.write8 dst emitted)) 4 (dst+1#64) (sitePC base 77)).setPC (sitePC base 50),
    ?_,ct,?_⟩
  · simpa only [roundTrace,plainTrace,List.map_cons,List.map_nil,if_neg low,List.append_assoc] using
      chain.trans (rq.trans (rp.trans (rw0.trans (rs.trans rt))))
  · rw [if_neg low]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · dsimp only [w,p,q]
      simpa (discharger := decide) only [reg_set_other,reg_pc,reg_mem] using z0
    · dsimp only [w,p,q]
      simpa (discharger := decide) only [reg_set_other,reg_pc,reg_mem] using z1
    · dsimp only [w,p,q]
      simpa (discharger := decide) only [reg_set_other,reg_pc,reg_mem] using z2
    · dsimp only [w,p,q]
      simpa (discharger := decide) only [reg_set_other,reg_pc,reg_mem] using z3
    · simp (discharger := decide) only [reg_pc,reg_set_same]
    · dsimp only [w,p,q]
      simpa (discharger := decide) only [reg_set_other,reg_pc,reg_mem] using z5
    · dsimp only [w,p,q]
      simp (discharger := decide) only [reg_set_other,reg_set_same,reg_pc,reg_mem]
    · change w.mem.write8 dst emitted = _
      rw [show w.mem = z.mem from rfl, zm]
      rfl

private theorem nat_succ_dec (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

private theorem span_empty (r : Region) (a : Address) : Span r a 0 := by
  intro j hj
  omega

private theorem count_nonzero (n : Nat) (bound : n + 1 < 2^64) : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro h
  have q := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at q
  change n + 1 = 0 at q
  omega

set_option maxHeartbeats 3500000 in
theorem emit_all {base : Address} {input output : Region}
    (codeExtent : (⟨base,416⟩ : Region).Valid) (codeApart : (⟨base,416⟩ : Region).Disjoint output)
    (inputApart : input.Disjoint output) (n : Nat) :
    ∀ (s : State) (src dst acc : Address) (held : Nat) (sextets : List (BitVec 6)),
      Cursor base 50 s → n < 2^64 → held < 8 →
      reg s 2 = src → reg s 3 = BitVec.ofNat 64 n → reg s 4 = dst →
      reg s 5 = acc → reg s 6 = BitVec.ofNat 64 held →
      let chars := readBytes s.mem src n
      let out := stream acc held sextets
      chars.mapM alphabet = some sextets →
      Span input src n → Span output dst out.length →
      (∀ j < n, s.mem.canRead (src + BitVec.ofNat 64 j) 1 = true) →
      (∀ j < out.length, s.mem.canWrite (dst + BitVec.ofNat 64 j) 1 = true) →
      ∃ t, Retires base s (emitTrace base src dst acc held chars sextets) t ∧ Cursor base 78 t ∧
        reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧ reg t 4 = dst + BitVec.ofNat 64 out.length ∧
        t.mem = s.mem.writeBytes dst out := by
  induction n with
  | zero =>
    intro s src dst acc held sextets start bound small atSrc atLen atDst atAcc atHeld chars out valid _ _ _ _
    have nil : sextets = [] := (Option.some.inj valid).symm
    subst sextets
    obtain ⟨run, cursor⟩ := step50_done start atLen
    refine ⟨s.setPC (sitePC base 78),run,cursor,rfl,rfl,?_,rfl⟩
    simpa [stream,out,reg_pc] using atDst
  | succ n ih =>
    intro s src dst acc held sextets start bound small atSrc atLen atDst atAcc atHeld chars out valid readSpan writeSpan readPerm writePerm
    let byte := s.mem.read8 src
    let tail := readBytes s.mem (src+1#64) n
    change ((byte :: tail).mapM alphabet) = some sextets at valid
    cases h : alphabet byte with
    | none => simp [List.mapM_cons,h] at valid
    | some digit =>
      cases rest : tail.mapM alphabet with
      | none => simp [List.mapM_cons,h,rest] at valid
      | some ds =>
        have shape : digit :: ds = sextets := by simpa [List.mapM_cons,h,rest] using valid
        subst sextets
        let next := push acc digit
        let lowByte := (next >>> (held+6-8)).truncate 8
        have permit : s.mem.canRead src 1 = true := by simpa using readPerm 0 (by omega)
        have canWrite (enough : 8 ≤ held+6) : output.Contains dst ∧ s.mem.canWrite dst 1 = true := by
          have positive : 0 < (stream acc held (digit :: ds)).length := by
            simp [stream, if_neg (Nat.not_lt_of_ge enough)]
          refine ⟨?_,?_⟩
          · simpa using writeSpan 0 positive
          · simpa using writePerm 0 positive
        obtain ⟨u, ru, cu, frame⟩ := emit_round start _ (count_nonzero n bound) acc held small atSrc atLen atDst atAcc
          atHeld permit rfl h output codeExtent codeApart canWrite
        have tailLoan : Span input (src+1#64) n := span_suffix readSpan
        have readNext (j : Nat) (hj : j < n) :
            s.mem.canRead (src+1#64+BitVec.ofNat 64 j) 1 = true := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact readPerm (1+j) (by omega)
        by_cases short : held+6 < 8
        · rw [if_pos short] at frame
          have same : u.mem = s.mem := frame.memory
          have nextWrite : Span output dst (stream next (held+6) ds).length := by
            simpa only [out, stream, if_pos short, next] using writeSpan
          have nextPerm (j : Nat) (inside : j < (stream next (held+6) ds).length) :
              u.mem.canWrite (dst + BitVec.ofNat 64 j) 1 = true := by
            rw [same]
            apply writePerm j
            simpa only [out, stream, if_pos short, next] using inside
          have rest' : (readBytes u.mem (src+1#64) n).mapM alphabet = some ds := same.symm ▸ rest
          obtain ⟨t,rt,ct,t0,t1,t4,tm⟩ := ih u (src+1#64) dst next (held+6) ds cu (by omega) short
            frame.source (nat_succ_dec n ▸ frame.remaining) frame.output frame.accumulator frame.bits rest'
            tailLoan nextWrite (fun j hj => same.symm ▸ readNext j hj) nextPerm
          refine ⟨t,?_,ct,t0.trans frame.status,t1.trans frame.record,?_,?_⟩
          · rw [same] at rt
            change Retires base s (emitTrace base src dst acc held (byte :: tail) (digit :: ds)) t
            simpa only [emitTrace,if_pos short] using ru.trans rt
          · simpa only [out, stream, if_pos short] using t4
          · rw [tm,same]
            simp only [out, stream,if_pos short]
            rfl
        · rw [if_neg short] at frame
          have same : u.mem = s.mem.write8 dst lowByte := frame.memory
          have data : readBytes u.mem (src+1#64) n = tail := by
            rw [same]
            exact byte_keeps_read inputApart lowByte tailLoan (canWrite (by omega)).1
          have nextWrite : Span output (dst+1#64) (stream next (held+6-8) ds).length := by
            apply span_suffix
            simpa only [out, stream, if_neg short, List.length_cons] using writeSpan
          have nextPerm (j : Nat) (inside : j < (stream next (held+6-8) ds).length) :
              u.mem.canWrite (dst + 1#64 + BitVec.ofNat 64 j) 1 = true := by
            rw [same]
            unfold Memory.canWrite
            rw [byte_keeps_permission]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            apply writePerm (1+j)
            simp only [out, stream, if_neg short,List.length_cons]
            change j < (stream (push acc digit) (held+6-8) ds).length at inside
            omega
          have rest' : (readBytes u.mem (src+1#64) n).mapM alphabet = some ds := data.symm ▸ rest
          have nextRead (j : Nat) (inside : j < n) :
              u.mem.canRead (src+1#64+BitVec.ofNat 64 j) 1 = true := by
            rw [same]
            change (s.mem.writeBytes dst [lowByte]).canRead _ 1 = _
            rw [Discv5.Copy.ARM64.writeBytes_readable]
            · exact readNext j inside
            · intro loc h0 h1
              obtain ⟨k,hk,rfl⟩ := h0
              obtain ⟨m,hm,sameAddr⟩ := h1
              have zeroK : k = 0 := by omega
              have zeroM : m = 0 := by simp at hm; omega
              subst k
              subst m
              simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at sameAddr
              apply inputApart (src+1#64+BitVec.ofNat 64 j) (tailLoan j inside)
              exact sameAddr.symm ▸ (canWrite (by omega)).1
          obtain ⟨t,rt,ct,t0,t1,t4,tm⟩ := ih u (src+1#64) (dst+1#64) next (held+6-8) ds cu (by omega) (by omega)
            frame.source (nat_succ_dec n ▸ frame.remaining) frame.output frame.accumulator frame.bits rest'
            tailLoan nextWrite nextRead nextPerm
          refine ⟨t,?_,ct,t0.trans frame.status,t1.trans frame.record,?_,?_⟩
          · rw [data] at rt
            change Retires base s (emitTrace base src dst acc held (byte :: tail) (digit :: ds)) t
            simpa only [emitTrace, if_neg short] using ru.trans rt
          · dsimp only [out]
            rw [stream, if_neg short, List.length_cons]
            rw [Nat.add_comm _ 1, BitVec.ofNat_add, ← BitVec.add_assoc]
            exact t4
          · rw [tm,same]
            simp only [out, stream,if_neg short,Memory.writeBytes]
            rfl

end Discv5.ENRTextDecode.ARM64
