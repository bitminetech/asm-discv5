import Proofs.Discv5ItemUIntEthLib
import Proofs.Discv5CopyX86_64
import Requirements.Discv5ItemUIntX86_64
import Proofs.Discv5ItemUIntX86_64Replay
import Proofs.Discv5StoreBEX86_64Contract

set_option linter.unusedSimpArgs false

namespace Discv5.ItemUInt.X86_64

open X86 Discv5.Baseline

private theorem in_region {r : Region} (fit : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at fit
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  omega

private def Fits (a : Authority) (s : Cpu) (e : Access) : Prop :=
  (∃ off, e.ip = s.rip + BitVec.ofNat 64 off ∧ 0 < e.width ∧ off + e.width ≤ 73) ∧
    (∀ addr width, e.read = some (addr,width) → ∀ j < width,
      a.readable (addr + BitVec.ofNat 64 j) ∧
        (((item s ≠ 0#64 ∧ (descriptor s).Contains (addr + BitVec.ofNat 64 j)) ∨
        (parsedBytes s ∧ (dataRegion s).Contains (addr + BitVec.ofNat 64 j))) ∨
        (returnSlot s).Contains (addr + BitVec.ofNat 64 j)))

private theorem fits_plain (a : Authority) (s : Cpu) (off width : Nat) (positive : 0 < width)
    (fit : off + width ≤ 73) : Fits a s (plain s.rip off width) :=
  ⟨⟨off,rfl,positive,fit⟩,by simp [plain]⟩

private theorem fits_return {a : Authority} {s : Cpu} (entry : Entry a s) :
    Fits a s (returned s.rip s.regs.rsp) := by
  refine ⟨⟨72,rfl,by change 0 < 1; decide,by change 72+1 ≤ 73; decide⟩,?_⟩
  intro addr width obs j hj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj obs).symm
  have loc := in_region (r := returnSlot s) entry.stackExtent j hj
  exact ⟨entry.stackReadable _ loc,.inr loc⟩

private theorem fits_meta {a : Authority} {s : Cpu} (entry : Entry a s) (present : item s ≠ 0#64)
    (off slot : Nat) (fit : off + 4 ≤ 73) (inside : slot+8 ≤ 24)
    (grant : ∀ j < 8, a.readable (item s + BitVec.ofNat 64 slot + BitVec.ofNat 64 j)) :
    Fits a s (read s.rip off 4 (item s + BitVec.ofNat 64 slot) 8) := by
  refine ⟨⟨off,rfl,by change 0 < 4; decide,fit⟩,?_⟩
  intro addr width obs j hj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj obs).symm
  refine ⟨grant j hj,.inl (.inl ⟨present,?_⟩)⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact in_region (r := descriptor s) (entry.itemExtent present) (slot+j) (by change _ < 24; omega)

private theorem valid_data {a : Authority} {s : Cpu} (entry : Entry a s) (parsed : parsedBytes s)
    (has : 0 < (length s).toNat) : (dataRegion s).Valid := by
  have bound := entry.payloadNoWrap parsed has
  have lt : (scratch s).toNat + 9408 + (payloadOffset s).toNat < 2^64 := by omega
  unfold dataRegion Region.Valid payloadAddress
  have p1 : (scratch s).toNat + 9408 < 2^64 := by omega
  have exactAddr : (scratch s + 9408#64 + payloadOffset s).toNat =
     (scratch s).toNat + 9408 + (payloadOffset s).toNat := by
    simp only [BitVec.toNat_add,show (9408#64).toNat = 9408 from rfl,Nat.mod_eq_of_lt p1,Nat.mod_eq_of_lt lt]
  rw [exactAddr]
  exact bound

private theorem fits_data {a : Authority} {s : Cpu} (entry : Entry a s) (parsed : parsedBytes s)
    (off i : Nat) (fit : off+4 ≤ 73) (inside : i < (length s).toNat) :
    Fits a s (read s.rip off 4 (payloadAddress s + BitVec.ofNat 64 i) 1) := by
  refine ⟨⟨off,rfl,by change 0 < 4; decide,fit⟩,?_⟩
  intro addr w obs j hj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj obs).symm
  have zero : j = 0 := by omega
  subst j
  have region := in_region (r := dataRegion s) (valid_data entry parsed (by omega)) i inside
  exact ⟨by simpa using entry.dataReadable parsed i inside,.inl (.inr ⟨parsed,by simpa using region⟩)⟩

private theorem loop_fits {a : Authority} {s : Cpu} (entry : Entry a s) (parsed : parsedBytes s)
    {i n : Nat} (bound : i+n ≤ (length s).toNat) {e : Access}
    (hit : e ∈ loopTrace s.rip s.regs.rsp n (payloadAddress s + BitVec.ofNat 64 i)) : Fits a s e := by
  induction n generalizing i with
  | zero =>
    simp only [loopTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact fits_plain _ _ 67 5 (by decide) (by decide)
    · exact fits_return entry
  | succ n ih =>
    simp only [loopTrace,List.cons_append,List.nil_append,List.mem_cons] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rest
    · exact fits_plain _ _ 48 4 (by decide) (by decide)
    · exact fits_data entry parsed 52 i (by decide) (by omega)
    · exact fits_plain _ _ 56 3 (by decide) (by decide)
    · exact fits_plain _ _ 59 3 (by decide) (by decide)
    · exact fits_plain _ _ 62 3 (by decide) (by decide)
    · exact fits_plain _ _ 65 2 (by decide) (by decide)
    · exact ih (i := i+1) (by omega) (by simpa [BitVec.ofNat_add,BitVec.add_assoc] using rest)

private theorem call_fits {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access} (seen : e ∈ callTrace s) :
    Fits a s e := by
  simp only [callTrace,List.cons_append,List.nil_append,List.mem_cons] at seen
  rcases seen with rfl | rfl | rfl | rfl | rest
  · exact fits_plain _ _ 0 2 (by decide) (by decide)
  · exact fits_plain _ _ 2 2 (by decide) (by decide)
  · exact fits_plain _ _ 4 3 (by decide) (by decide)
  · exact fits_plain _ _ 7 2 (by decide) (by decide)
  · split at rest
    · obtain rfl := List.mem_singleton.mp rest
      exact fits_return entry
    next present =>
      simp only [List.cons_append,List.nil_append,List.mem_cons] at rest
      rcases rest with rfl | rfl | rest
      · simpa using fits_meta entry present 9 0 (by decide) (by decide)
          (by intro j hj; simpa using entry.kindReadable present j hj)
      · exact fits_plain _ _ 13 2 (by decide) (by decide)
      · split at rest
        · obtain rfl := List.mem_singleton.mp rest
          exact fits_return entry
        next bytes =>
          have bytes := Decidable.not_not.mp bytes
          simp only [List.cons_append,List.nil_append,List.mem_cons] at rest
          rcases rest with rfl | rfl | rfl | rest
          · exact fits_meta entry present 15 16 (by decide) (by decide) (entry.lengthReadable present bytes)
          · exact fits_plain _ _ 19 4 (by decide) (by decide)
          · exact fits_plain _ _ 23 2 (by decide) (by decide)
          · split at rest
            · obtain rfl := List.mem_singleton.mp rest
              exact fits_return entry
            next bound =>
              have parsed : parsedBytes s := ⟨present,bytes,by omega⟩
              simp only [List.cons_append,List.nil_append,List.mem_cons] at rest
              rcases rest with rfl | rfl | rfl | rfl | rest
              · exact fits_meta entry present 25 8 (by decide) (by decide) (entry.offsetReadable parsed)
              · exact fits_plain _ _ 29 8 (by decide) (by decide)
              · exact fits_plain _ _ 37 3 (by decide) (by decide)
              · exact fits_plain _ _ 40 2 (by decide) (by decide)
              · split at rest
                · simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
                  rcases rest with rfl | rfl
                  · exact fits_plain _ _ 67 5 (by decide) (by decide)
                  · exact fits_return entry
                next nz =>
                  simp only [List.cons_append,List.nil_append,List.mem_cons] at rest
                  rcases rest with rfl | rfl | rest
                  · have h : 0 < (length s).toNat := Nat.pos_of_ne_zero (fun h => nz (BitVec.eq_of_toNat_eq h))
                    simpa using fits_data entry parsed 42 0 (by decide) h
                  · exact fits_plain _ _ 46 2 (by decide) (by decide)
                  · split at rest
                    · obtain rfl := List.mem_singleton.mp rest
                      exact fits_return entry
                    · exact loop_fits entry parsed (i := 0) (n := (length s).toNat) (by omega)
                        (by simpa using rest)

private theorem call_grant {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access} (seen : e ∈ callTrace s) :
    Granted a s e := by
  obtain ⟨⟨off,pc,positive,fit⟩,load⟩ := call_fits entry seen
  refine ⟨positive,?_,load⟩
  intro j hj
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have h := in_region (r := code s) entry.codeExtent (off+j) (by change _ < 73; omega)
  exact ⟨h,entry.codeExecutable _ h⟩

private theorem call_length (s : Cpu) : (callTrace s).length ≤ 65 := by
  have lenLoop (base stack p : Address) (n : Nat) : (loopTrace base stack n p).length = 6*n+2 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [loopTrace,ih]; omega
  by_cases missing : item s = 0#64 <;> by_cases bytes : kind s = 1#64 <;>
    by_cases large : 8 < (length s).toNat <;> by_cases empty : length s = 0#64 <;>
    by_cases zero : s.mem.read (payloadAddress s) = 0#8 <;>
    simp [callTrace,missing,bytes,large,empty,zero,lenLoop] <;> omega

private theorem replay_unique {base stop : Address} {s a b : Cpu} {xs ys : List Access}
    (left : Retires base s xs a) (right : Retires base s ys b)
    (ar : a.rip = stop) (br : b.rip = stop)
    (ax : ∀ ev ∈ xs, ev.ip ≠ stop) (bx : ∀ ev ∈ ys, ev.ip ≠ stop) : a = b ∧ xs = ys := by
  have obsIp (i : Instr) (s : Cpu) : (observe i s).ip = s.rip := by
    unfold observe
    split <;> first | rfl | (split <;> rfl)
  induction left generalizing b ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (bx _ List.mem_cons_self ((obsIp _ _).trans ar))
  | next i live fetch member step frame rest ih =>
    cases right with
    | done => exact False.elim (ax _ List.mem_cons_self ((obsIp _ _).trans br))
    | next j _ fetch' _ step' _ rest' =>
      cases Option.some.inj (fetch.symm.trans fetch')
      cases step.symm.trans step'
      obtain ⟨rfl,rfl⟩ := ih rest' ar br
        (fun e h => ax e (List.mem_cons_of_mem _ h)) (fun e h => bx e (List.mem_cons_of_mem _ h))
      exact ⟨rfl,rfl⟩

private theorem complete_unique {s a b : Cpu} {xs ys : List Access}
    (left : Completed s a xs) (right : Completed s b ys) : a = b ∧ xs = ys :=
  replay_unique left.1 right.1 left.2.1 right.2.1 left.2.2 right.2.2

private theorem completed {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∃ t, Completed s t (callTrace s) ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = (result s).getD 0 ∧ t.regs.rdx = (if (result s).isSome then 1#64 else 0#64) := by
  obtain ⟨t,run,ret,stack,val,ok⟩ := replay entry.loaded entry.live entry.codeCanonical entry.returnCanonical
  refine ⟨t,⟨run,ret,?_⟩,stack,val,ok⟩
  intro ev seen eq
  have grant := call_grant entry seen
  have atPC : (code s).Contains ev.ip := by simpa using (grant.2.1 0 grant.1).1
  exact entry.returnOutside (eq ▸ atPC)

private theorem facts {a : Authority} {s t : Cpu} {trace : List Access}
    (entry : Entry a s) (run : Completed s t trace) :
    trace = callTrace s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = (result s).getD 0 ∧ t.regs.rdx = (if (result s).isSome then 1#64 else 0#64) := by
  obtain ⟨_,model,sp,val,ok⟩ := completed entry
  obtain ⟨rfl,rfl⟩ := complete_unique run model
  exact ⟨rfl,sp,val,ok⟩

private theorem same_projection {a b : Cpu} (same : SamePublic a b) :
    callTrace a = callTrace b ∧ result a = result b := by
  obtain ⟨pc,sp,_,scratch,item,kind,length,payload⟩ := same
  by_cases null : X86_64.item a = 0#64
  · have other : X86_64.item b = 0#64 := item.symm.trans null
    simp [callTrace,result,reference,pc,sp,scratch,null,other]
  · have other : X86_64.item b ≠ 0#64 := fun h => null (item.trans h)
    have kinds := kind null
    by_cases bytes : X86_64.kind a = 1#64
    · have bBytes := kinds.symm.trans bytes
      have len := length null bytes
      by_cases large : 8 < (X86_64.length a).toNat
      · have bLarge : 8 < (X86_64.length b).toNat := len ▸ large
        simp [callTrace,result,reference,pc,sp,scratch,item,null,other,
          bytes,bBytes,large,bLarge]
      · have bLarge : ¬8 < (X86_64.length b).toNat := len ▸ large
        obtain ⟨loc,data⟩ := payload ⟨null,bytes,by omega⟩
        have addr : payloadAddress a = payloadAddress b := by simp only [payloadAddress,scratch,loc]
        by_cases zero : X86_64.length a = 0#64
        · have bZero := len.symm.trans zero
          simp [callTrace,result,reference,pc,sp,item,null,other,bytes,bBytes,
            large,bLarge,zero,bZero]
        · have bZero : X86_64.length b ≠ 0#64 := fun h => zero (len.trans h)
          have heads : a.mem.read (payloadAddress a) = b.mem.read (payloadAddress b) := by
            have sizes : 0 < (X86_64.length a).toNat := Nat.pos_of_ne_zero (fun h => zero (BitVec.eq_of_toNat_eq h))
            let n := (X86_64.length a).toNat - 1
            have eq : (X86_64.length a).toNat = n+1 := by omega
            change Copy.X86_64.readBytes a.mem (payloadAddress a) (X86_64.length a).toNat =
              Copy.X86_64.readBytes b.mem (payloadAddress b) (X86_64.length b).toNat at data
            rw [← len,eq] at data
            exact (List.cons.inj data).1
          have headAt : a.mem.read (payloadAddress b) = b.mem.read (payloadAddress b) := by
            rw [← addr]
            rw [heads,addr]
          simp [callTrace,result,reference,pc,sp,item,null,other,bytes,bBytes,
            large,bLarge,zero,bZero,heads,headAt,addr,len,data]
    · have bBytes : X86_64.kind b ≠ 1#64 := fun h => bytes (kinds.trans h)
      simp [callTrace,result,reference,pc,sp,scratch,item,null,other,bytes,bBytes]

private theorem reference_result :
    ∀ a s t trace, Entry a s → Completed s t trace →
      t.regs.rax = (result s).getD 0 ∧ t.regs.rdx = (if (result s).isSome then 1#64 else 0#64) := by
  intro a s t trace entry run
  exact (facts entry run).2.2

private theorem abi : requirements.abi := by
  intro a s t trace entry run
  exact ⟨run.2.1,(facts entry run).2.1,(congrArg Cpu.ms run.1.frame).symm.trans entry.live,run.1.frame⟩

private theorem memory_safety : requirements.memorySafety := by
  intro a s t trace entry run
  exact ⟨fun ev seen => call_grant entry ((facts entry run).1 ▸ seen),run.1.memory⟩

private theorem termination : requirements.termination := by
  intro a s entry
  obtain ⟨t,exe,_,_,_⟩ := completed entry
  exact ⟨t,callTrace s,exe,call_length s,fun _ _ other => complete_unique other exe⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro a s t trace writes entry run peer ev seen
    obtain ⟨_,exec,data⟩ := call_grant entry ((facts entry run).1 ▸ seen)
    refine ⟨?_,?_⟩
    · intro j hj w hw h
      exact (peer w hw).1 (h ▸ (exec j hj).1)
    · intro addr n read j hj w hw h
      rcases (data addr n read j hj).2 with (⟨present,within⟩ | ⟨parsed,within⟩) | stack
      · exact (peer w hw).2.1 present (h ▸ within)
      · exact (peer w hw).2.2.1 parsed (h ▸ within)
      · exact (peer w hw).2.2.2 (h ▸ stack)
  · intro a s t trace writes entry run
    rw [run.1.memory]

private theorem public_trace : requirements.publicTrace := by
  intro a b s u t v left right ea eb same ha hb
  rw [(facts ea ha).1,(facts eb hb).1,(same_projection same).1]

private theorem disclosure : requirements.disclosure := by
  intro a b s u t v left right ea eb same ha hb
  obtain ⟨va,sa⟩ := reference_result a s t left ea ha
  obtain ⟨vb,sb⟩ := reference_result b u v right eb hb
  have eq := (same_projection same).2
  exact ⟨public_trace a b s u t v left right ea eb same ha hb,ha.2.1.trans (same.2.2.1.trans hb.2.1.symm),
    by rw [va,vb,eq],by rw [sa,sb,eq]⟩

private theorem timing : requirements.timing := by
  intro cost a b s u t v left right ea eb same ha hb
  rw [public_trace a b s u t v left right ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_,fun _ _ _ run => ⟨run.frame,run.memory.symm⟩⟩
  intro i seen
  simp only [instructions,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | rfl

private theorem ethlib_result_eq (s : Cpu) : ethlibResult s = result s := by
  unfold ethlibResult result
  apply ethlibReference_eq
  intro described same
  split at same
  · contradiction
  · cases same
    exact Discv5.Copy.X86_64.readBytes_length _ _ _

theorem verified : EqualStatement where
  reference := by
    intro a s t trace entry run
    rw [ethlib_result_eq]
    exact reference_result a s t trace entry run
  abi := abi
  memorySafety := memory_safety
  termination := termination
  concurrency := concurrency
  publicTrace := public_trace
  disclosure := disclosure
  timing := timing
  effects := effects

end Discv5.ItemUInt.X86_64

theorem X86_64.discv5_item_uint.equal : Discv5.ItemUInt.X86_64.EqualStatement :=
  Discv5.ItemUInt.X86_64.verified
