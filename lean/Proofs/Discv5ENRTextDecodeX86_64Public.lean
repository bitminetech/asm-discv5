import Proofs.Discv5ENRTextDecodeX86_64Call
import Proofs.Discv5ENRTextDecodeX86_64Execution

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

private theorem class_length (base : Address) (byte : BitVec 8) : (classTrace base byte).length ≤ 14 := by
  unfold classTrace
  split <;> simp
  split <;> simp
  split <;> simp
  split <;> simp
  split <;> simp

private theorem conversion_length (base : Address) (byte : BitVec 8) : (convertTrace base byte).length ≤ 15 := by
  unfold convertTrace
  split <;> simp
  split <;> simp
  split <;> simp
  split <;> simp

private theorem validation_length (base : Address) (mem : Mem) (p : Address) (n : Nat) :
    (validationTrace base mem p n).length ≤ 18*n+2 := by
  induction n generalizing p with
  | zero => simp [validationTrace,validationCheck]
  | succ n ih =>
    unfold validationTrace
    simp only [List.length_append]
    have one : (validationRound base p (mem.read p)).length ≤ 18 := by
      have h := class_length base (mem.read p)
      simp [validationRound,validationCheck]
      omega
    split
    · have rest := ih (p+1#64)
      omega
    · simp
      omega

private theorem emitter_length (base out value : Address) (held : Nat) :
    (emitterTrace base out value held).length ≤ 12 := by
  unfold emitterTrace
  split <;> simp

private theorem decode_length (base src dst value : Address) (held : Nat)
    (bytes : List (BitVec 8)) (symbols : List (BitVec 6)) :
    (decodeTrace base src dst value held bytes symbols).length ≤ 32*bytes.length+2 := by
  induction bytes generalizing src dst value held symbols with
  | nil => simp [decodeTrace,decodeCheck]
  | cons byte bs ih =>
    cases symbols with
    | nil => simp [decodeTrace,decodeCheck]
    | cons x xs =>
      have a := conversion_length base byte
      have b := emitter_length base dst (push value x) held
      have c := ih (src+1#64) (if held+6 ≥ 8 then dst+1#64 else dst)
        (push value x) (if held+6 ≥ 8 then held+6-8 else held+6) xs
      simp only [decodeTrace,consumeTrace,decodeCheck,List.length_append,List.length_cons,List.length_nil]
      omega

theorem full_length (s : Cpu) : (fullTrace s).length ≤ 80+50*(count s).toNat := by
  have len : (bodyBytes s).length = bodySize s := Discv5.Copy.X86_64.readBytes_length _ _ _
  have validation := validation_length s.rip s.mem (bodyAddress s) (bodySize s)
  have n : bodySize s ≤ (count s).toNat := Nat.sub_le _ _
  unfold fullTrace beforeReturnTrace
  simp only [spillTrace,ingress,restores,List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil]
  split
  · simp
    omega
  simp only [List.length_append,prefixTrace,List.length_cons,List.length_nil]
  split
  · unfold afterPrefixTrace
    simp only [List.length_append]
    have l : (lengthTrace s.rip (bodySize s)).length ≤ 7 := by unfold lengthTrace; split <;> simp
    split
    · simp
      omega
    simp only [List.length_append]
    split
    · simp
      omega
    rename_i digits parsed
    have decode := decode_length s.rip (bodyAddress s) (record s+24#64) 0 0 (bodyBytes s) digits
    rw [len] at decode
    have cap : (capacityTrace s.rip (size s).toNat (groups digits).length).length ≤ 6 := by
      unfold capacityTrace
      split <;> simp <;> split <;> simp
    have pad : (padTrace s.rip s.mem (bodyAddress s) (bodySize s)).length ≤ 19 := by
      have classes (byte : BitVec 8) : (padClassTrace s.rip byte).length ≤ 9 := by
        unfold padClassTrace
        repeat' split
        all_goals simp <;> omega
      have masks (byte : BitVec 8) (even : Bool) : (padMaskTrace s.rip byte even).length ≤ 5 := by
        unfold padMaskTrace
        cases even <;> simp only [Bool.false_eq_true, if_false, if_true]
        all_goals
          repeat' split
          all_goals simp <;> omega
      unfold padTrace
      by_cases full : bodySize s % 4 < 2
      · simp [full]
      · have c := classes (s.mem.read (tailAddress (bodyAddress s) (bodySize s)))
        have m := masks (s.mem.read (tailAddress (bodyAddress s) (bodySize s))) (decide (bodySize s % 2 = 0))
        simp only [if_neg full, List.length_append, List.length_cons, List.length_nil]
        split <;> simp <;> omega
    split
    · simp only [capacitySetupTrace,List.length_append,List.length_cons,List.length_nil]
      split <;> simp only [List.length_nil,List.length_append,publishTraceAt,List.length_cons] <;> omega
    · simp
      omega
  · simp
    omega

private theorem body_drop (s : Cpu) (enough : 4 ≤ (count s).toNat) :
    bodyBytes s = (inputBytes s).drop 4 := by
  have n : (count s).toNat = bodySize s+1+1+1+1 := by unfold bodySize; omega
  unfold inputBytes bodyBytes
  rw [n]
  have ptr : textStart s+1+1+1+1 = bodyAddress s := by
    unfold bodyAddress
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  simp only [Discv5.Copy.X86_64.readBytes,List.drop_succ_cons,List.drop_zero,ptr]

private theorem prefix_take (s : Cpu) (enough : 4 ≤ (count s).toNat) :
    prefixMatches s = true ↔ (inputBytes s).take 4 = [101#8,110#8,114#8,58#8] := by
  have n : (count s).toNat = bodySize s+1+1+1+1 := by unfold bodySize; omega
  unfold inputBytes prefixMatches
  rw [n]
  simp only [decide_eq_true_eq,Discv5.Copy.X86_64.readBytes,List.take_succ_cons,List.take_zero,List.cons.injEq,and_true]
  change ((s.mem.readN (textStart s) 4).truncate 32 = _) ↔ _
  exact prefix_words _ _

private theorem public_spill {a b : Cpu} (rip : a.rip = b.rip) (sp : a.regs.rsp = b.regs.rsp) :
    (spillTrace a).map publicAccess = (spillTrace b).map publicAccess := by
  simp only [spillTrace,List.map_append,List.map_map]
  rw [rip]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp [publicAccess,writing,wordAddress,sp]

theorem public_full_trace {a b : Cpu} (same : SamePublic a b) :
    (fullTrace a).map publicAccess = (fullTrace b).map publicAccess := by
  obtain ⟨rip,sp,ret,texts,dest,offsets,counts,sizes,bytes⟩ := same
  have out : (restores a).map publicAccess = (restores b).map publicAccess := by
    simp [restores,wordAddress,rip,sp]
  have init := public_spill rip sp
  have length : bodySize a = bodySize b := by simp [bodySize,counts]
  have input : bodyAddress a = bodyAddress b := by simp [bodyAddress,textStart,texts,offsets]
  have ins : ingress a.rip (text a) = ingress b.rip (text b) := by rw [rip,texts]
  unfold fullTrace beforeReturnTrace
  simp only [List.map_append,init,out,ins]
  by_cases short : (count a).toNat < 4
  · have shortB : (count b).toNat < 4 := counts ▸ short
    simp only [short,shortB,if_true]
  have largeA : 4 ≤ (count a).toNat := by omega
  have largeB : 4 ≤ (count b).toNat := counts ▸ largeA
  have longB : ¬(count b).toNat < 4 := by omega
  simp only [short,longB,if_false,List.map_append]
  have prefixTraceEq : prefixTrace a.rip a = prefixTrace b.rip b := by
    unfold prefixTrace prefixAddress
    change [reading a.rip 36 4 (text a+8#64) 8,plain a.rip 40 3,
      reading a.rip 43 6 (text a+offset a) 4,plain a.rip 49 6] = _
    change _ = [reading b.rip 36 4 (text b+8#64) 8,plain b.rip 40 3,
      reading b.rip 43 6 (text b+offset b) 4,plain b.rip 49 6]
    rw [rip,texts,offsets]
  rw [prefixTraceEq]
  have prefixEq : prefixMatches a = prefixMatches b := Bool.eq_iff_iff.mpr (by
    rw [prefix_take a largeA,prefix_take b largeB,bytes])
  rw [prefixEq]
  cases valid : prefixMatches b
  · rfl
  have body : bodyBytes a = bodyBytes b := by rw [body_drop a largeA,body_drop b largeB,bytes]
  have sameReads : readBytes b.mem (bodyAddress b) (bodySize b) =
      readBytes a.mem (bodyAddress b) (bodySize b) := by
    rw [← input,← length]
    change readBytes b.mem (bodyAddress a) (bodySize a) = bodyBytes a
    rw [body,input,length]
    rfl
  have validates := validation_trace_stable b.rip (bodyAddress b) (bodySize b) sameReads
  have rest : afterPrefixTrace a = afterPrefixTrace b := by
    have pad := pad_observables_stable sameReads b.rip
    have allowed : padAllows b.mem (bodyAddress b) (bodySize b) =
        padAllows a.mem (bodyAddress b) (bodySize b) := propext pad.2
    unfold afterPrefixTrace
    simp only [rip, length, input, ← validates, body, dest, sizes, pad.1, allowed]
  rw [rest]

end Discv5.ENRTextDecode.X86_64
