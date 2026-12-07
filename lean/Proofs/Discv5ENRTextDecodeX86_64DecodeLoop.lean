import Proofs.Discv5ENRTextDecodeX86_64Consume

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (writeBytes)

def emitterTrace (base out value : Address) (held : Nat) : List Access :=
  [plain base 254 4,plain base 258 3,plain base 261 4,plain base 265 4,plain base 269 2] ++
    if held+6 < 8 then [] else
    [plain base 271 4,plain base 275 3,plain base 278 3,plain base 281 3,
      writing base 284 4 out 1 (((value >>> (held+6-8)).truncate 8).zeroExtend 64),plain base 288 3,plain base 291 2]

def decodeTrace (base inputAddr out value : Address) (held : Nat) :
    List (BitVec 8) → List (BitVec 6) → List Access
  | byte::rest, sextet::tail =>
    let next := push value sextet
    let written := held+6 ≥ 8
    consumeTrace base inputAddr byte ++ emitterTrace base out next held ++
      decodeTrace base (inputAddr+1#64) (if written then out+1#64 else out) next
        (if written then held+6-8 else held+6) rest tail
  | _,_ => decodeCheck base

structure DecodeGrant (base inputAddr out : Address) (inSize outSize : Nat) : Prop where
  data : ∀ i < inSize, ∀ j < outSize, inputAddr + BitVec.ofNat 64 i ≠ out + BitVec.ofNat 64 j
  code : ∀ i < byteImage.length, ∀ j < outSize, base + BitVec.ofNat 64 i ≠ out + BitVec.ofNat 64 j

private theorem readBytes_frame (m : Mem) (dst src : Address) (b : BitVec 8) (n : Nat)
    (apart : ∀ i < n, src + BitVec.ofNat 64 i ≠ dst) :
    readBytes (m.write dst b) src n = readBytes m src n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes]
    change (m.write dst b).read src :: readBytes (m.write dst b) (src+1#64) n =
      m.read src :: readBytes m (src+1#64) n
    rw [Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by omega))]
    rw [ih]
    intro i hi
    rw [offset_add]
    exact apart (1+i) (by omega)

private theorem grant_tail {base src dst : Address} {m n : Nat}
    (grant : DecodeGrant base src dst (m+1) n) :
    DecodeGrant base (src+1#64) dst m n := by
  refine ⟨?_,grant.code⟩
  intro i hi j hj
  rw [offset_add]
  exact grant.data (1+i) (by omega) j hj

private theorem grant_output_tail {base src dst : Address} {m n : Nat}
    (grant : DecodeGrant base src dst (m+1) (n+1)) :
    DecodeGrant base (src+1#64) (dst+1#64) m n := by
  refine ⟨?_,?_⟩
  · intro i hi j hj
    rw [offset_add,offset_add]
    exact grant.data (1+i) (by omega) (1+j) (by omega)
  · intro i hi j hj
    rw [offset_add]
    exact grant.code i hi (1+j) (by omega)

set_option maxHeartbeats 8000000 in
theorem decode_loop {s : Cpu} (entry : Entry s) (bytes : List (BitVec 8))
    {u : Cpu} (start : Cursor s.rip 52 u) (symbols : List (BitVec 6))
    (alphabetRead : bytes.mapM alphabet = some symbols)
    (count : u.regs.r12.toNat = bytes.length)
    (source : readBytes u.mem u.regs.rbx bytes.length = bytes)
    (small : u.regs.r15.toNat < 8)
    (grant : DecodeGrant s.rip u.regs.rbx u.regs.r13 bytes.length (stream u.regs.r14 u.regs.r15.toNat symbols).length) :
    let decoded := stream u.regs.r14 u.regs.r15.toNat symbols
    ∃ t, Retires s.rip u (decodeTrace s.rip u.regs.rbx u.regs.r13 u.regs.r14 u.regs.r15.toNat bytes symbols) t ∧
      Cursor s.rip 84 t ∧ t.mem = writeBytes u.mem u.regs.r13 decoded ∧
      t.regs.r13 = u.regs.r13 + BitVec.ofNat 64 decoded.length ∧ t.regs.rbp = u.regs.rbp ∧ t.regs.rsp = u.regs.rsp := by
  induction bytes generalizing u symbols with
  | nil =>
    cases Option.some.inj alphabetRead
    have zero : u.regs.r12 = 0#64 := BitVec.eq_of_toNat_eq count
    obtain ⟨t,run,next,regs,mem⟩ := decode_done entry start zero
    exact ⟨t,run,next,mem,by rw [regs]; simp [stream],by rw [regs],by rw [regs]⟩
  | cons byte rest ih =>
    cases ha : alphabet byte with
    | none => simp [List.mapM_cons,ha] at alphabetRead
    | some sextet =>
      cases hs : rest.mapM alphabet with
      | none => simp [List.mapM_cons,ha,hs] at alphabetRead
      | some syms =>
        have symbolsEq : sextet::syms = symbols := by simpa [List.mapM_cons,ha,hs] using alphabetRead
        subst symbols
        intro decoded
        have head : u.mem.read u.regs.rbx = byte := by
          change u.mem.read u.regs.rbx :: readBytes u.mem (u.regs.rbx+1#64) rest.length = byte::rest at source
          exact (List.cons.inj source).1
        have tail : readBytes u.mem (u.regs.rbx+1#64) rest.length = rest := by
          change u.mem.read u.regs.rbx :: readBytes u.mem (u.regs.rbx+1#64) rest.length = byte::rest at source
          exact (List.cons.inj source).2
        have more : u.regs.r12 ≠ 0#64 := by
          intro h
          rw [h] at count
          exact Nat.noConfusion count
        have hb : alphabet (u.mem.read u.regs.rbx) = some sextet := by rw [head,ha]
        obtain ⟨v,rv,cv,mem,regs⟩ := consume_byte entry start more sextet hb
        have inputNext : v.regs.rbx = u.regs.rbx+1#64 := by rw [regs]; rfl
        have destSame : v.regs.r13 = u.regs.r13 := by rw [regs]; rfl
        have heldSame : v.regs.r15 = u.regs.r15 := by rw [regs]; rfl
        have valueSame : v.regs.r14 = u.regs.r14 := by rw [regs]; rfl
        have known : v.regs.r8 = sextet.zeroExtend 64 := by rw [regs]; rfl
        have recordSame : v.regs.rbp = u.regs.rbp := by rw [regs]; rfl
        have stackSame : v.regs.rsp = u.regs.rsp := by rw [regs]; rfl
        have remain : v.regs.r12.toNat = rest.length := by
          simp only [List.length_cons] at count
          rw [regs]
          change (u.regs.r12-1#64).toNat = _
          rw [BitVec.toNat_sub_of_le (by change 1 ≤ u.regs.r12.toNat; omega),count]
          rfl
        let nextValue := push u.regs.r14 sextet
        let nextBits := u.regs.r15.toNat+6
        have bits : pushedBits v = nextBits := by unfold pushedBits nextBits; rw [heldSame]
        have accum : accumulator v sextet = nextValue := by unfold accumulator nextValue; rw [valueSame]
        have image (emit : 8 ≤ pushedBits v) : ImageLoaded s.rip
            (v.mem.writeN v.regs.r13 ((outputByte v sextet).zeroExtend 64) 1) := by
          apply image_after_write cv.loaded
          intro i hi j hj
          have outNonempty : 0 < decoded.length := by
            change 0 < (stream u.regs.r14 u.regs.r15.toNat (sextet::syms)).length
            have none : ¬ nextBits < 8 := by rw [bits] at emit; omega
            simp only [stream,show ¬ u.regs.r15.toNat+6 < 8 from none,if_false,List.length_cons]
            omega
          have zero : j = 0 := by omega
          subst j
          rw [destSame]
          exact grant.code i hi 0 outNonempty
        obtain ⟨w,rw',cw,fw⟩ := emit_step entry cv sextet known (heldSame.symm ▸ small) image
        have pcbs : w.regs.r12.toNat = rest.length := by rw [fw.left,remain]
        have outAcc : w.regs.r14 = nextValue := fw.accumulator.trans accum
        have recSame : w.regs.rbp = u.regs.rbp := fw.record.trans recordSame
        have spSame : w.regs.rsp = u.regs.rsp := fw.stack.trans stackSame
        have inNext : w.regs.rbx = u.regs.rbx+1#64 := fw.input.trans inputNext
        rw [head] at rv
        have emitter : emitTrace s.rip v sextet = emitterTrace s.rip u.regs.r13 nextValue u.regs.r15.toNat := by
          unfold emitTrace emitterTrace outputByte pushedBits
          rw [destSame,accum,heldSame]
        rw [emitter] at rw'
        by_cases quiet : nextBits < 8
        · have cQuiet : pushedBits v < 8 := bits.symm ▸ quiet
          have dEq : decoded = stream nextValue nextBits syms := by
            simp only [decoded,stream,show u.regs.r15.toNat+6 < 8 from quiet,if_true,nextValue,nextBits]
          have held : w.regs.r15.toNat = nextBits := by simpa only [bits,quiet,if_true] using fw.held
          have out : w.regs.r13 = u.regs.r13 := by simpa only [cQuiet,if_true,destSame] using fw.out
          have m : w.mem = u.mem := by simpa only [cQuiet,if_true,mem] using fw.mem
          have src : readBytes w.mem w.regs.rbx rest.length = rest := by rw [m,inNext]; exact tail
          have perm : DecodeGrant s.rip w.regs.rbx w.regs.r13 rest.length
              (stream w.regs.r14 w.regs.r15.toNat syms).length := by
            rw [inNext,out,outAcc,held,← dEq]
            exact grant_tail grant
          obtain ⟨t,rt,ct,memory,pointer,record,stack⟩ := ih cw syms hs pcbs src
            (by rw [held]; exact quiet) perm
          rw [m,out,outAcc,held,← dEq] at memory
          rw [out,outAcc,held,← dEq] at pointer
          rw [inNext,out,outAcc,held] at rt
          refine ⟨t,?_,ct,memory,pointer,record.trans recSame,stack.trans spSame⟩
          have noEmit : ¬ 8 ≤ u.regs.r15.toNat+6 := by unfold nextBits at quiet; omega
          simpa only [decodeTrace,noEmit,if_false,nextValue,nextBits,List.append_assoc] using rv.trans (rw'.trans rt)
        · have cEmit : ¬ pushedBits v < 8 := bits.symm ▸ quiet
          let outByte := (nextValue >>> (nextBits-8)).truncate 8
          have dEq : decoded = outByte :: stream nextValue (nextBits-8) syms := by
            simp only [decoded,stream,show ¬ u.regs.r15.toNat+6 < 8 from quiet,if_false,outByte,nextValue,nextBits]
          have held : w.regs.r15.toNat = nextBits-8 := by simpa only [bits,quiet,if_false] using fw.held
          have out : w.regs.r13 = u.regs.r13+1#64 := by simpa only [cEmit,if_false,destSame] using fw.out
          have m : w.mem = u.mem.write u.regs.r13 outByte := by
            simpa only [bits,quiet,if_false,mem,destSame,outputByte,accum] using fw.mem
          have allowed : DecodeGrant s.rip u.regs.rbx u.regs.r13 (rest.length+1)
              ((stream nextValue (nextBits-8) syms).length+1) := by
            have same : (stream u.regs.r14 u.regs.r15.toNat (sextet::syms)).length =
                (stream nextValue (nextBits-8) syms).length+1 := congrArg List.length dEq
            rw [← same]
            exact grant
          have src : readBytes w.mem w.regs.rbx rest.length = rest := by
            rw [m,inNext,readBytes_frame]
            · exact tail
            · intro i hi
              rw [offset_add]
              simpa using allowed.data (1+i) (by omega) 0 (by omega)
          have perm : DecodeGrant s.rip w.regs.rbx w.regs.r13 rest.length
              (stream w.regs.r14 w.regs.r15.toNat syms).length := by
            rw [inNext,out,outAcc,held]
            exact grant_output_tail allowed
          obtain ⟨t,rt,ct,memory,pointer,record,stack⟩ := ih cw syms hs pcbs src
            (by rw [held]; unfold nextBits; omega) perm
          rw [inNext,out,outAcc,held] at rt
          refine ⟨t,?_,ct,?_,?_,record.trans recSame,stack.trans spSame⟩
          · have yes : 8 ≤ u.regs.r15.toNat+6 := by unfold nextBits at quiet; omega
            simpa only [decodeTrace,yes,if_true,nextValue,nextBits,List.append_assoc] using rv.trans (rw'.trans rt)
          · rw [dEq,memory,m,out,outAcc,held]
            rfl
          · rw [dEq,pointer,out,outAcc,held,List.length_cons,offset_add]
            congr 2
            omega

end Discv5.ENRTextDecode.X86_64
