import Proofs.Discv5ItemUIntEthLib
import Requirements.Discv5ItemUIntARM64
import Proofs.Discv5ItemUIntARM64
import Proofs.Discv5StoreBEARM64Contract

set_option linter.unusedSimpArgs false

namespace Discv5.ItemUInt.ARM64

open Arm64 Discv5.Baseline

private theorem in_region {r : Region} (fit : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at fit
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  omega

private def Fits (s : State) (e : Access) : Prop :=
  (∃ off, e.pc = s.pc + BitVec.ofNat 64 off ∧ off % 4 = 0 ∧ off + 4 ≤ 92) ∧
    (∀ a w, e.read = some (a,w) → s.mem.canRead a w = true ∧ ∀ j < w,
      (item s ≠ 0#64 ∧ (itemRegion s).Contains (a + BitVec.ofNat 64 j)) ∨
      (parsedBytes s ∧ (dataRegion s).Contains (a + BitVec.ofNat 64 j)))

private theorem fits_plain (s : State) (off : Nat) (even : off % 4 = 0) (fit : off + 4 ≤ 92) :
    Fits s (plain s.pc off) :=
  ⟨⟨off,rfl,even,fit⟩,by simp [plain]⟩

private theorem fits_meta {s : State} (entry : Entry s) (present : item s ≠ 0#64)
    (off slot : Nat) (even : off % 4 = 0) (fit : off + 4 ≤ 92) (inside : slot + 8 ≤ 24)
    (grant : s.mem.canRead (item s + BitVec.ofNat 64 slot) 8 = true) :
    Fits s (read s.pc off (item s + BitVec.ofNat 64 slot) 8) := by
  refine ⟨⟨off,rfl,even,fit⟩,?_⟩
  intro a w obs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj obs).symm
  refine ⟨grant,fun j hj => .inl ⟨present,?_⟩⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact in_region (r := itemRegion s) (entry.itemExtent present) (slot+j) (by change _ < 24; omega)

private theorem valid_data {s : State} (entry : Entry s) (parsed : parsedBytes s) (has : 0 < (length s).toNat) :
    (dataRegion s).Valid := by
  have bound := entry.payloadNoWrap parsed has
  have lt : (scratch s).toNat + 9408 + (payloadOffset s).toNat < 2^64 := by omega
  unfold dataRegion Region.Valid payloadAddress
  have p1 : (scratch s).toNat + 9408 < 2^64 := by omega
  have exactAddr : (scratch s + 9408#64 + payloadOffset s).toNat =
     (scratch s).toNat + 9408 + (payloadOffset s).toNat := by
    simp only [BitVec.toNat_add,show (9408#64).toNat = 9408 from rfl,Nat.mod_eq_of_lt p1,Nat.mod_eq_of_lt lt]
  rw [exactAddr]
  exact bound

private theorem fits_data {s : State} (entry : Entry s) (parsed : parsedBytes s)
    (off i : Nat) (even : off % 4 = 0) (fit : off + 4 ≤ 92) (inside : i < (length s).toNat) :
    Fits s (read s.pc off (payloadAddress s + BitVec.ofNat 64 i) 1) := by
  refine ⟨⟨off,rfl,even,fit⟩,?_⟩
  intro a w obs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj obs).symm
  refine ⟨entry.inputReadable parsed i inside,?_⟩
  intro j hj
  have zero : j = 0 := by omega
  subst j
  have region := in_region (r := dataRegion s) (valid_data entry parsed (by omega)) i inside
  exact .inr ⟨parsed,by simpa using region⟩

private theorem loop_fits {s : State} (entry : Entry s) (parsed : parsedBytes s)
    {i n : Nat} (bound : i + n ≤ (length s).toNat) {e : Access}
    (hit : e ∈ loopTrace s.pc (payloadAddress s + BitVec.ofNat 64 i) n) : Fits s e := by
  induction n generalizing i with
  | zero =>
    simp only [loopTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact fits_plain _ 84 (by decide) (by decide)
    · exact fits_plain _ 88 (by decide) (by decide)
  | succ n ih =>
    simp only [loopTrace,List.cons_append,List.nil_append,List.mem_cons] at hit
    rcases hit with rfl | rfl | rfl | rfl | rest
    · exact fits_data entry parsed 68 i (by decide) (by decide) (by omega)
    · exact fits_plain _ 72 (by decide) (by decide)
    · exact fits_plain _ 76 (by decide) (by decide)
    · exact fits_plain _ 80 (by decide) (by decide)
    · exact ih (i := i + 1) (by omega) (by simpa [BitVec.ofNat_add,BitVec.add_assoc] using rest)

private theorem call_fits {s : State} (entry : Entry s) {e : Access} (hit : e ∈ callTrace s) : Fits s e := by
  simp only [callTrace,List.cons_append,List.nil_append,List.mem_cons] at hit
  rcases hit with rfl | rfl | rfl | rest
  · exact fits_plain _ 0 (by decide) (by decide)
  · exact fits_plain _ 4 (by decide) (by decide)
  · exact fits_plain _ 8 (by decide) (by decide)
  · split at rest
    · obtain rfl := List.mem_singleton.mp rest
      exact fits_plain _ 88 (by decide) (by decide)
    next present =>
      simp only [List.cons_append,List.nil_append,List.mem_cons] at rest
      rcases rest with rfl | rfl | rfl | rest
      · simpa using fits_meta entry present 12 0 (by decide) (by decide) (by decide)
          (by simpa using entry.kindReadable present)
      · exact fits_plain _ 16 (by decide) (by decide)
      · exact fits_plain _ 20 (by decide) (by decide)
      · split at rest
        · obtain rfl := List.mem_singleton.mp rest
          exact fits_plain _ 88 (by decide) (by decide)
        next bytes =>
          have bytes := Decidable.not_not.mp bytes
          simp only [List.cons_append,List.nil_append,List.mem_cons] at rest
          rcases rest with rfl | rfl | rfl | rest
          · exact fits_meta entry present 24 16 (by decide) (by decide) (by decide)
              (entry.lengthReadable present bytes)
          · exact fits_plain _ 28 (by decide) (by decide)
          · exact fits_plain _ 32 (by decide) (by decide)
          · split at rest
            · obtain rfl := List.mem_singleton.mp rest
              exact fits_plain _ 88 (by decide) (by decide)
            next bound =>
              have parsed : parsedBytes s := ⟨present,bytes,by omega⟩
              simp only [List.cons_append,List.nil_append,List.mem_cons] at rest
              rcases rest with rfl | rfl | rfl | rfl | rfl | rfl | rest
              · exact fits_meta entry present 36 8 (by decide) (by decide) (by decide) (entry.offsetReadable parsed)
              · exact fits_plain _ 40 (by decide) (by decide)
              · exact fits_plain _ 44 (by decide) (by decide)
              · exact fits_plain _ 48 (by decide) (by decide)
              · exact fits_plain _ 52 (by decide) (by decide)
              · exact fits_plain _ 56 (by decide) (by decide)
              · split at rest
                · simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
                  rcases rest with rfl | rfl
                  · exact fits_plain _ 84 (by decide) (by decide)
                  · exact fits_plain _ 88 (by decide) (by decide)
                next nz =>
                  simp only [List.cons_append,List.nil_append,List.mem_cons] at rest
                  rcases rest with rfl | rfl | rest
                  · have positive : 0 < (length s).toNat := Nat.pos_of_ne_zero (fun h => nz (BitVec.eq_of_toNat_eq h))
                    simpa using fits_data entry parsed 60 0 (by decide) (by decide) positive
                  · exact fits_plain _ 64 (by decide) (by decide)
                  · split at rest
                    · obtain rfl := List.mem_singleton.mp rest
                      exact fits_plain _ 88 (by decide) (by decide)
                    · exact loop_fits entry parsed (i := 0) (n := (length s).toNat) (by omega) (by simpa using rest)

private theorem call_granted {s : State} (entry : Entry s) {e : Access} (seen : e ∈ callTrace s) :
    Granted s e := by
  obtain ⟨⟨off,pc,align,fit⟩,read⟩ := call_fits entry seen
  refine ⟨?_,?_,read⟩
  · intro j hj
    rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
    exact in_region (r := code s) entry.codeExtent (off+j) (by change _ < 92; omega)
  · have eq : off = 4 * (off / 4) := by omega
    have i : off / 4 < 23 := by omega
    have grant := (entry.loaded ⟨off / 4,i⟩).2.1
    rw [pc,eq]
    exact grant

private theorem call_length (s : State) : (callTrace s).length ≤ 51 := by
  have countLoop (base p : Address) (n : Nat) : (loopTrace base p n).length = 4*n + 2 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [loopTrace,ih]; omega
  by_cases missing : item s = 0#64 <;> by_cases bytes : kind s = 1#64 <;>
    by_cases large : 8 < (length s).toNat <;> by_cases empty : length s = 0#64 <;>
    by_cases zero : s.mem.read8 (payloadAddress s) = 0#8 <;>
    simp [callTrace,missing,bytes,large,empty,zero,countLoop] <;> omega

private theorem replay_unique {base stop : Address} {s a b : State} {xs ys : List Access}
    (left : Retires base s xs a) (right : Retires base s ys b)
    (ar : a.pc = stop) (br : b.pc = stop)
    (ax : ∀ ev ∈ xs, ev.pc ≠ stop) (bx : ∀ ev ∈ ys, ev.pc ≠ stop) : a = b ∧ xs = ys := by
  induction left generalizing b ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (bx _ List.mem_cons_self ar)
  | next i live fetch member step frame rest ih =>
    cases right with
    | done => exact False.elim (ax _ List.mem_cons_self br)
    | next j _ fetch' _ step' _ rest' =>
      cases Option.some.inj (fetch.symm.trans fetch')
      cases step.symm.trans step'
      obtain ⟨rfl,rfl⟩ := ih rest' ar br
        (fun e h => ax e (List.mem_cons_of_mem _ h)) (fun e h => bx e (List.mem_cons_of_mem _ h))
      exact ⟨rfl,rfl⟩

private theorem first_return {base stop : Address} {s t : State} {trace : List Access}
    (run : Retires base s trace t) (inside : ∀ ev ∈ trace, ev.pc ≠ stop) :
    StepsUntil (program base) (fun u => u.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next inst live fetch _ step _ tail ih =>
    refine .step (inside _ List.mem_cons_self) ?_ (ih (fun ev h => inside ev (List.mem_cons_of_mem _ h)))
    rw [← step]
    exact .exec live fetch

private theorem noHooks (base addr : Address) : (program base).externAt? addr = none := rfl

private theorem step_deterministic (base : Address) {s a b : State}
    (left : Step (program base) s a) (right : Step (program base) s b) : a = b := by
  cases left <;> cases right <;> simp_all [noHooks]

private theorem first_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b) (ar : a.pc = stop) (br : b.pc = stop) :
    a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      cases step_deterministic base first second
      exact ih rest ar br

private theorem completed {s : State} (entry : Entry s) :
    ∃ t, Completed s t (callTrace s) ∧ t.readReg64 .x0 = returnedValue s ∧ t.readReg64 .x1 = returnedStatus s := by
  obtain ⟨t, run, ret, value, status⟩ := replay entry
  refine ⟨t, ⟨run, ret, ?_⟩, value,status⟩
  intro ev seen eq
  have inside : (code s).Contains ev.pc := by simpa using (call_granted entry seen).1 0 (by decide)
  exact entry.linkOutside (eq ▸ inside)

private theorem replay_facts {s t : State} {trace : List Access} (entry : Entry s)
    (run : Completed s t trace) :
    trace = callTrace s ∧ t.readReg64 .x0 = returnedValue s ∧ t.readReg64 .x1 = returnedStatus s := by
  obtain ⟨_, expected, value,status⟩ := completed entry
  obtain ⟨rfl,rfl⟩ := replay_unique run.1 expected.1 run.2.1 expected.2.1 run.2.2 expected.2.2
  exact ⟨rfl,value,status⟩


private theorem reference_result :
    ∀ s t trace, Entry s → Completed s t trace →
      t.readReg64 .x0 = returnedValue s ∧ t.readReg64 .x1 = returnedStatus s := by
  intro s t trace entry run
  exact (replay_facts entry run).2

private theorem abi : requirements.abi := by
  intro s t trace entry run
  have h := run.1.preserves
  exact ⟨run.2.1, show (kept t).sp = (kept s).sp from congrArg State.sp h.ambient,
    (show (kept t).status = (kept s).status from congrArg State.status h.ambient).trans entry.running,h⟩

private theorem memory_safety : requirements.memorySafety := by
  intro s t trace entry run
  exact ⟨fun _ seen => call_granted entry ((replay_facts entry run).1 ▸ seen),
    show (kept t).mem = (kept s).mem from congrArg State.mem run.1.preserves.ambient⟩

private theorem termination : requirements.termination := by
  intro s entry
  obtain ⟨t, run, _⟩ := completed entry
  have steps := first_return run.1 run.2.2
  exact ⟨t, callTrace s, run, call_length s, steps, fun _ other ret => first_unique other steps ret run.2.1⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro s t trace writes entry run peer ev member
    obtain ⟨codeAddr, _, data⟩ := (memory_safety s t trace entry run).1 ev member
    refine ⟨?_,?_⟩
    · intro j hj w hw eq
      exact (peer w hw).1 (eq ▸ codeAddr j hj)
    · intro a width read j hj w hw eq
      rcases (data a width read).2 j hj with ⟨nonnull, region⟩ | ⟨parsed, region⟩
      · exact (peer w hw).2.1 nonnull (eq ▸ region)
      · exact (peer w hw).2.2 parsed (eq ▸ region)
  · intro s t trace writes entry run
    rw [(memory_safety s t trace entry run).2]

private theorem same_projection {a b : State} (same : SamePublic a b) :
    callTrace a = callTrace b ∧ returnedValue a = returnedValue b ∧ returnedStatus a = returnedStatus b := by
  obtain ⟨pc,_,_,scratch,item,kind,length,payload⟩ := same
  by_cases null : ARM64.item a = 0#64
  · have other : ARM64.item b = 0#64 := item.symm.trans null
    simp [callTrace,returnedValue,returnedStatus,result,reference,pc,scratch,null,other]
  · have other : ARM64.item b ≠ 0#64 := fun h => null (item.trans h)
    have kinds := kind null
    by_cases bytes : ARM64.kind a = 1#64
    · have bBytes := kinds.symm.trans bytes
      have len := length null bytes
      by_cases large : 8 < (ARM64.length a).toNat
      · have bLarge : 8 < (ARM64.length b).toNat := len ▸ large
        simp [callTrace,returnedValue,returnedStatus,result,reference,pc,scratch,item,null,other,
          bytes,bBytes,large,bLarge]
      · have bLarge : ¬8 < (ARM64.length b).toNat := len ▸ large
        obtain ⟨loc,data⟩ := payload ⟨null,bytes,by omega⟩
        have addr : payloadAddress a = payloadAddress b := by simp only [payloadAddress,scratch,loc]
        by_cases zero : ARM64.length a = 0#64
        · have bZero := len.symm.trans zero
          simp [callTrace,returnedValue,returnedStatus,result,reference,pc,item,null,other,bytes,bBytes,
            large,bLarge,zero,bZero]
        · have bZero : ARM64.length b ≠ 0#64 := fun h => zero (len.trans h)
          have heads : a.mem.read8 (payloadAddress a) = b.mem.read8 (payloadAddress b) := by
            have sizes : 0 < (ARM64.length a).toNat := Nat.pos_of_ne_zero (fun h => zero (BitVec.eq_of_toNat_eq h))
            let n := (ARM64.length a).toNat - 1
            have eq : (ARM64.length a).toNat = n+1 := by omega
            change Copy.ARM64.readBytes a.mem (payloadAddress a) (ARM64.length a).toNat =
              Copy.ARM64.readBytes b.mem (payloadAddress b) (ARM64.length b).toNat at data
            rw [← len,eq] at data
            exact (List.cons.inj data).1
          have headAt : a.mem.read8 (payloadAddress b) = b.mem.read8 (payloadAddress b) := by
            rw [← addr]
            rw [heads,addr]
          simp [callTrace,returnedValue,returnedStatus,result,reference,pc,item,null,other,bytes,bBytes,
            large,bLarge,zero,bZero,heads,headAt,addr,len,data]
    · have bBytes : ARM64.kind b ≠ 1#64 := fun h => bytes (kinds.trans h)
      simp [callTrace,returnedValue,returnedStatus,result,reference,pc,scratch,item,null,other,bytes,bBytes]

private theorem public_trace : requirements.publicTrace := by
  intro a b af bf ta tb ea eb same ha hb
  rw [(replay_facts ea ha).1,(replay_facts eb hb).1,(same_projection same).1]

private theorem disclosure : requirements.disclosure := by
  intro a b af bf ta tb ea eb same ha hb
  obtain ⟨va,sa⟩ := reference_result a af ta ea ha
  obtain ⟨vb,sb⟩ := reference_result b bf tb eb hb
  exact ⟨public_trace a b af bf ta tb ea eb same ha hb,ha.2.1.trans (same.2.2.1.trans hb.2.1.symm),
    va.trans ((same_projection same).2.1.trans vb.symm),sa.trans ((same_projection same).2.2.trans sb.symm)⟩

private theorem timing : requirements.timing := by
  intro cost a b af bf ta tb ea eb same ha hb
  rw [public_trace a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_,fun s t _ run => ⟨run.preserves,
    show (kept t).mem = (kept s).mem from congrArg State.mem run.preserves.ambient⟩⟩
  intro i member
  simp only [instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

private theorem ethlib_result_eq (s : State) : ethlibResult s = result s := by
  unfold ethlibResult result
  apply ethlibReference_eq
  intro described same
  split at same
  · contradiction
  · cases same
    exact Discv5.Copy.ARM64.readBytes_length _ _ _

theorem verified : EqualStatement where
  reference := by
    intro s t trace entry run
    rw [ethlibValue, ethlibStatus, ethlib_result_eq]
    exact reference_result s t trace entry run
  abi := abi
  memorySafety := memory_safety
  termination := termination
  concurrency := concurrency
  publicTrace := public_trace
  disclosure := disclosure
  timing := timing
  effects := effects

end Discv5.ItemUInt.ARM64

theorem ARM64.discv5_item_uint.equal : Discv5.ItemUInt.ARM64.EqualStatement :=
  Discv5.ItemUInt.ARM64.verified
