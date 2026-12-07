import Proofs.Discv5ENRTextDecodeX86_64Call
import Proofs.Discv5ENRTextDecodeX86_64Execution

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

def DataGranted (s : Cpu) (ev : Access) : Prop :=
  (∀ addr n, ev.read = some (addr,n) → span (textRegion s) addr n ∨
    span (recordRegion s) addr n ∨ span (stackExtent s) addr n) ∧
  (∀ addr n value, ev.write = some (addr,n,value) → span (recordRegion s) addr n ∨ span (stackFrame s) addr n)

def DataTrace (s : Cpu) (trace : List Access) : Prop := ∀ e ∈ trace, DataGranted s e

@[simp] theorem data_nil (s : Cpu) : DataTrace s [] := by simp [DataTrace]

@[simp] theorem data_cons (s : Cpu) (e : Access) (xs : List Access) :
    DataTrace s (e::xs) ↔ DataGranted s e ∧ DataTrace s xs := by
  simp only [DataTrace,List.mem_cons,or_imp,forall_and]
  simp only [forall_eq]

@[simp] theorem data_append (s : Cpu) (xs ys : List Access) :
    DataTrace s (xs++ys) ↔ DataTrace s xs ∧ DataTrace s ys := by
  simp [DataTrace,List.mem_append,or_imp,forall_and]

@[simp] theorem data_plain (s : Cpu) (base : Address) (off n : Nat) :
    DataGranted s (plain base off n) := by simp [DataGranted,plain]

@[simp] theorem data_reading (s : Cpu) (base addr : Address) (off len n : Nat) :
    DataGranted s (reading base off len addr n) ↔
      span (textRegion s) addr n ∨ span (recordRegion s) addr n ∨ span (stackExtent s) addr n := by
  constructor
  · intro h; exact h.1 _ _ rfl
  · intro h
    refine ⟨?_,?_⟩
    · intro p q eq
      cases eq
      exact h
    · intro p q v impossible
      cases impossible

@[simp] theorem data_writing (s : Cpu) (base addr value : Address) (off len n : Nat) :
    DataGranted s (writing base off len addr n value) ↔
      span (recordRegion s) addr n ∨ span (stackFrame s) addr n := by
  constructor
  · intro h; exact h.2 _ _ _ rfl
  · intro h
    refine ⟨?_,?_⟩
    · intro p q impossible
      cases impossible
    · intro p q v eq
      cases eq
      exact h

private theorem stackBase_valid {s : Cpu} (entry : Entry s) : (stackFrame s).Valid := by
  have valid := stack_valid entry
  change (s.regs.rsp-56#64).toNat+64 ≤ 2^64 at valid
  change (s.regs.rsp-56#64).toNat+56 ≤ 2^64
  omega

theorem stackFrame_inside (s : Cpu) {a : Address} (h : (stackFrame s).Contains a) :
    (stackExtent s).Contains a := by
  change (s.regs.rsp-56#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp-56#64).toNat+56 at h
  change (s.regs.rsp-56#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp-56#64).toNat+64
  omega

private theorem spill_spans {s : Cpu} (entry : Entry s) (i : Nat) (small : i < 6) :
    span (stackFrame s) (wordAddress s i) 8 := by
  intro j hj
  have eq : wordAddress s i + BitVec.ofNat 64 j =
      (stackFrame s).base + BitVec.ofNat 64 (56-8*(i+1)+j) := by
    have h : 56 = 8*(i+1) + (56-8*(i+1)) := by omega
    change s.regs.rsp - BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 j =
      s.regs.rsp - BitVec.ofNat 64 56 + BitVec.ofNat 64 (56-8*(i+1)+j)
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    congr 1
    rw [show BitVec.ofNat 64 56 = BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 (56-8*(i+1)) from by
      rw [← BitVec.ofNat_add,← h]]
    rw [← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [eq]
  exact offset_in (stackBase_valid entry) (by change _ < 56; omega)

private theorem spill_data {s : Cpu} (entry : Entry s) : DataTrace s (spillTrace s) := by
  unfold spillTrace
  rw [data_append]
  refine ⟨?_,by simp⟩
  intro ev h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact (data_writing ..).2 (.inr (spill_spans entry i (List.mem_range.mp hi)))

private theorem restore_data {s : Cpu} (entry : Entry s) : DataTrace s (restores s) := by
  simp only [restores,data_cons,data_nil,data_plain,data_reading,true_and,and_true]
  exact ⟨.inr (.inr (saved_range entry 5 (by decide))),.inr (.inr (saved_range entry 4 (by decide))),
    .inr (.inr (saved_range entry 3 (by decide))),.inr (.inr (saved_range entry 2 (by decide))),
    .inr (.inr (saved_range entry 1 (by decide))),.inr (.inr (saved_range entry 0 (by decide))),
    .inr (.inr (return_range entry))⟩

private theorem shift_span {r : Region} {p : Address} {n : Nat} (s : span r p (n+1)) :
    span r (p+1#64) n := by
  intro i hi
  rw [offset_add]
  exact s (1+i) (by omega)

private theorem class_data (s : Cpu) (b : BitVec 8) :
    DataTrace s (classTrace s.rip b) := by
  unfold classTrace
  simp only [data_append,data_cons,data_nil,data_plain,true_and]
  split
  · simp
  split
  · simp
  split
  · simp
  split <;> simp <;> split <;> simp

private theorem conversion_data (s : Cpu) (b : BitVec 8) :
    DataTrace s (convertTrace s.rip b) := by
  unfold convertTrace
  simp only [data_append,data_cons,data_nil,data_plain,true_and]
  split
  · simp
  split
  · simp
  split
  · simp
  split <;> simp

private theorem validation_data {s : Cpu} {p : Address} {n : Nat} {m : Mem}
    (input : span (textRegion s) p n) : DataTrace s (validationTrace s.rip m p n) := by
  induction n generalizing p with
  | zero => simp [validationTrace,validationCheck]
  | succ n ih =>
    have first : span (textRegion s) p 1 := fun i hi => input i (by omega)
    rw [validationTrace,data_append]
    constructor
    · simp [validationRound,validationCheck,class_data,first]
    · split
      · exact ih (shift_span input)
      · simp

private theorem decode_data {s : Cpu} {src dst value : Address} {held : Nat}
    (bytes : List (BitVec 8)) (symbols : List (BitVec 6))
    (readSpan : span (textRegion s) src bytes.length)
    (writeSpan : span (recordRegion s) dst (stream value held symbols).length) :
    DataTrace s (decodeTrace s.rip src dst value held bytes symbols) := by
  induction bytes generalizing src dst value held symbols with
  | nil => simp [decodeTrace,decodeCheck]
  | cons byte tail ih =>
    cases symbols with
    | nil => simp [decodeTrace,decodeCheck]
    | cons symbol rest =>
      have first : span (textRegion s) src 1 := fun i hi => readSpan i (by simp; omega)
      have consume : DataTrace s (consumeTrace s.rip src byte) := by
        simp [consumeTrace,decodeCheck,conversion_data,first]
      rw [decodeTrace,data_append,data_append]
      refine ⟨⟨consume,?_⟩,?_⟩
      · unfold emitterTrace
        split
        · simp
        · rename_i emit
          have output : span (recordRegion s) dst 1 := by
            intro i hi
            apply writeSpan
            unfold stream
            rw [if_neg emit]
            simp
            omega
          simp [output]
      · by_cases emit : 8 ≤ held+6
        · have enough : ¬ held+6 < 8 := by omega
          simp only [if_pos emit]
          apply ih rest (shift_span readSpan)
          apply shift_span
          simpa only [stream,enough,if_false,List.length_cons] using writeSpan
        · have quiet : held+6 < 8 := by omega
          simp only [if_neg emit]
          apply ih rest (shift_span readSpan)
          simpa only [stream,quiet,if_true] using writeSpan

private theorem pad_data {s : Cpu} (entry : Entry s) (large : 4 ≤ (count s).toNat) :
    DataTrace s (padTrace s.rip s.mem (bodyAddress s) (bodySize s)) := by
  unfold padTrace
  rw [data_append]
  constructor
  · simp
  split
  · simp
  · rename_i noFull
    have grant : span (textRegion s) (tailAddress (bodyAddress s) (bodySize s)) 1 := by
      intro j hj
      have zero : j = 0 := by omega
      subst j
      simpa [tailAddress] using text_body_span entry large (bodySize s - 1) (by omega)
    simp only [data_append, data_cons, data_reading, Or.inl grant, data_nil, and_true, true_and]
    constructor
    · unfold padClassTrace
      repeat' split <;> simp
    · split
      · simp
      · unfold padMaskTrace
        repeat' split <;> simp

private theorem after_prefix_data {s : Cpu} (entry : Entry s) (large : 4 ≤ (count s).toNat) :
    DataTrace s (afterPrefixTrace s) := by
  unfold afterPrefixTrace
  rw [data_append]
  constructor
  · unfold lengthTrace
    split <;> simp
  split
  · simp
  rw [data_append]
  refine ⟨validation_data (text_body_span entry large),?_⟩
  split
  · simp
  · rename_i symbols parsed
    rw [data_append]
    refine ⟨pad_data entry large, ?_⟩
    by_cases ok : padAllows s.mem (bodyAddress s) (bodySize s)
    · simp only [if_pos ok]
      simp only [data_append]
      refine ⟨⟨?_,?_⟩,?_⟩
      · have root : span (recordRegion s) (record s) 8 := by
          simpa using output_span entry (off:=0) (n:=8) (by omega)
        simp [capacitySetupTrace,root]
      · unfold capacityTrace
        split <;> simp <;> split <;> simp
      · split
        · simp
        · rename_i fit
          have output : span (recordRegion s) (record s+24#64) (groups symbols).length :=
            output_span entry (off:=24) (by omega)
          refine (data_append ..).mpr ⟨?_,?_⟩
          · apply decode_data
            · rw [show (bodyBytes s).length = bodySize s from Discv5.Copy.X86_64.readBytes_length _ _ _]
              exact text_body_span entry large
            · change span (recordRegion s) (record s+24#64) (stream 0 0 symbols).length
              rw [stream_groups]
              exact output
          · simp [publishTraceAt,output_span entry (off:=8) (n:=8) (by omega),
              output_span entry (off:=16) (n:=8) (by omega)]
    · simp [ok]

theorem full_data {s : Cpu} (entry : Entry s) : DataTrace s (fullTrace s) := by
  unfold fullTrace
  rw [data_append]
  refine ⟨?_,restore_data entry⟩
  unfold beforeReturnTrace
  simp only [data_append]
  refine ⟨⟨spill_data entry,?_⟩,?_⟩
  · simp [ingress,text_metadata entry (off:=16) (n:=8) (by decide)]
  split
  · simp
  rename_i large
  rw [data_append]
  refine ⟨?_,?_⟩
  · simp [prefixTrace,prefixAddress,show s.regs.rdi + s.mem.readN (s.regs.rdi+8#64) 8 = textStart s from rfl,
      text_metadata entry (off:=8) (n:=8) (by decide),text_prefix_span entry (by omega)]
  split
  · exact after_prefix_data entry (by omega)
  · simp

theorem memory_frame {base : Address} {entryState s t : Cpu} {xs : List Access}
    (run : Retires base s xs t) (all : DataTrace entryState xs)
    (a : Address) (outside : ¬ InOutput entryState a) :
    t.mem.read a = s.mem.read a := by
  induction run with
  | done => rfl
  | @next s u t xs instr _ _ _ _ _ memory rest ih =>
    have grants := (data_cons ..).mp all
    rw [ih grants.2,memory]
    cases e : (observe instr s).write with
    | none => simp [write,e]
    | some data =>
      rcases data with ⟨addr,n,value⟩
      simp only [write,e]
      apply writeN_outside
      intro i hi same
      apply outside
      rcases grants.1.2 addr n value e with r | stack
      · exact .inl (same ▸ r i hi)
      · exact .inr (same ▸ stack i hi)

theorem granted_trace {initial u t : Cpu} {xs : List Access}
    (entry : Entry initial) (run : Retires initial.rip u xs t)
    (data : DataTrace initial xs) (image : ImageLoaded initial.rip u.mem) :
    ∀ e ∈ xs, Granted initial e := by
  induction run with
  | done => simp
  | @next s v t xs instr _ fetched _ _ _ mem tail ih =>
    have nextData := (data_cons ..).mp data
    intro e hit
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨fetch_extent entry.codeExtent image fetched,nextData.1.1,nextData.1.2⟩
    · apply ih nextData.2 _ e later
      rw [mem]
      cases effect : (observe instr s).write with
      | none => simpa [write,effect] using image
      | some w =>
        rcases w with ⟨addr,n,value⟩
        simp only [write,effect]
        rcases nextData.1.2 addr n value effect with output | stack
        · exact code_after_output entry image output
        · apply image_after_write image
          intro i hi j hj same
          exact entry.stackCodeSeparate _ (offset_in entry.codeExtent hi)
            (same ▸ stackFrame_inside initial (stack j hj))

end Discv5.ENRTextDecode.X86_64
