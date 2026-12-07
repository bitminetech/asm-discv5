import Proofs.Discv5ENRTextEthLib
import Proofs.Discv5ENRTextDecodeX86_64Short
import Proofs.Discv5ENRTextDecodeX86_64Prefix

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Copy.X86_64 (writeBytes)

theorem Retires.memory {base : Address} {s t : Cpu} {trace : List Access} (run : Retires base s trace t) :
    t.mem = trace.foldl write s.mem := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ _ memory _ ih => rw [List.foldl_cons,← memory]; exact ih

def initialSpills (s : Cpu) : Mem := (spillTrace s).foldl write s.mem

def bodyAddress (s : Cpu) : Address := textStart s+4#64
def bodySize (s : Cpu) : Nat := (count s).toNat-4
def bodyBytes (s : Cpu) : List (BitVec 8) := readBytes s.mem (bodyAddress s) (bodySize s)

def canonicalOutput (s : Cpu) (output : List (BitVec 8)) : Mem :=
  ((writeBytes (initialSpills s) (record s+24#64) output).writeN (record s+8#64) 24 8).writeN
    (record s+16#64) (BitVec.ofNat 64 output.length) 8

def returnedMemory (s : Cpu) : Mem :=
  match result s with
  | .decoded bytes => canonicalOutput s bytes
  | _ => initialSpills s

theorem frame_bytes {a b : Mem} (dest : Address) (n : Nat)
    (same : ∀ i < n, b.read (dest + BitVec.ofNat 64 i) = a.read (dest + BitVec.ofNat 64 i)) :
    readBytes b dest n = readBytes a dest n := by
  induction n generalizing dest with
  | zero => rfl
  | succ n ih =>
    change b.read dest :: readBytes b (dest+1#64) n = a.read dest :: readBytes a (dest+1#64) n
    rw [show b.read dest = a.read dest by simpa using same 0 (by omega),ih]
    intro i hi
    rw [offset_add]
    exact same (1+i) (by omega)

theorem text_metadata {s : Cpu} (entry : Entry s) {off n : Nat} (fit : off+n ≤ 24) :
    span (textRegion s) (text s + BitVec.ofNat 64 off) n := by
  intro i hi
  rw [offset_add]
  apply offset_in entry.inputExtent
  have layout := entry.layout
  change off+i < (textSize s).toNat
  omega

theorem text_body_span {s : Cpu} (entry : Entry s) (large : 4 ≤ (count s).toNat) :
    span (textRegion s) (bodyAddress s) (bodySize s) := by
  intro i hi
  have layout := entry.layout
  change i < (count s).toNat-4 at hi
  have offEq : offset s = BitVec.ofNat 64 (offset s).toNat := by simp
  have addrEq : bodyAddress s + BitVec.ofNat 64 i =
      text s + BitVec.ofNat 64 ((offset s).toNat + 4 + i) := by
    unfold bodyAddress textStart
    calc
      _ = text s + BitVec.ofNat 64 (offset s).toNat + 4#64 + BitVec.ofNat 64 i :=
        congrArg (fun off => text s + off + 4#64 + BitVec.ofNat 64 i) offEq
      _ = _ := by
        change text s + BitVec.ofNat 64 (offset s).toNat + BitVec.ofNat 64 4 + BitVec.ofNat 64 i = _
        rw [offset_add,offset_add,Nat.add_assoc]
  rw [addrEq]
  exact offset_in entry.inputExtent (by change _ < (textSize s).toNat; omega)

theorem output_span {s : Cpu} (entry : Entry s) {off n : Nat} (fit : off+n ≤ max 24 (size s).toNat) :
    span (recordRegion s) (record s + BitVec.ofNat 64 off) n := by
  intro i hi
  rw [offset_add]
  exact offset_in entry.outputExtent (by change off+i < max 24 (size s).toNat; omega)

theorem save_span_read {s t : Cpu} {r : Region} {p : Address} {n : Nat}
    (frame : ∀ a, ¬(stackExtent s).Contains a → t.mem.read a = s.mem.read a)
    (grant : span r p n) (separate : r.Disjoint (stackExtent s)) :
    t.mem.readN p n = s.mem.readN p n := by
  apply readN_frame
  intro i hi
  exact frame _ (separate _ (grant i hi))

theorem preserve_text_offset {s t : Cpu} (entry : Entry s)
    (ptr : text t = text s) (frame : ∀ a, ¬(stackExtent s).Contains a → t.mem.read a = s.mem.read a) :
    offset t = offset s := by
  change t.mem.readN (text t+8#64) 8 = _
  rw [ptr]
  exact save_span_read frame (text_metadata entry (off:=8) (by decide)) entry.stackTextSeparate

theorem preserve_body {s t : Cpu} (entry : Entry s) (large : 4 ≤ (count s).toNat)
    (frame : ∀ a, ¬(stackExtent s).Contains a → t.mem.read a = s.mem.read a) :
    readBytes t.mem (bodyAddress s) (bodySize s) = bodyBytes s := by
  apply frame_bytes
  intro i hi
  exact frame _ (entry.stackTextSeparate _ (text_body_span entry large i hi))

theorem payload_matches {s : Cpu} (large : 4 ≤ (count s).toNat) (validPrefix : prefixMatches s = true) :
    payload (inputBytes s) =
      if bodySize s % 4 = 1 then none else (bodyBytes s).mapM alphabet := by
  have n : (count s).toNat = bodySize s+1+1+1+1 := by unfold bodySize; omega
  have packed := decide_eq_true_eq.mp validPrefix
  have bytes : s.mem.read (textStart s) = 101#8 ∧
    s.mem.read (textStart s + 1) = 110#8 ∧ s.mem.read (textStart s + 1 + 1) = 114#8 ∧
    s.mem.read (textStart s + 1 + 1 + 1) = 58#8 := (prefix_words s.mem (textStart s)).1 packed
  unfold inputBytes
  rw [n]
  simp only [Discv5.Copy.X86_64.readBytes,payload,bytes.1,bytes.2.1,bytes.2.2.1,bytes.2.2.2,true_and]
  have ptr : textStart s+1+1+1+1 = bodyAddress s := by
    unfold bodyAddress
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  rw [ptr,Discv5.Copy.X86_64.readBytes_length]
  by_cases remains : bodySize s % 4 = 1 <;> simp [remains,bodyBytes]

theorem code_after_output {s : Cpu} (entry : Entry s) {m : Mem} (loaded : ImageLoaded s.rip m)
    {addr value : Address} {width : Nat} (inside : span (recordRegion s) addr width) :
    ImageLoaded s.rip (m.writeN addr value width) := by
  apply image_after_write loaded
  intro i hi j hj same
  exact entry.codeSeparate _ (offset_in entry.codeExtent hi) (same ▸ inside j hj)

theorem output_write_frame {s : Cpu} {m : Mem} {writeAddr value readAddr : Address}
    {w n : Nat} (inside : span (recordRegion s) writeAddr w)
    (outside : ∀ i < n, ¬(recordRegion s).Contains (readAddr+BitVec.ofNat 64 i)) :
    (m.writeN writeAddr value w).readN readAddr n = m.readN readAddr n := by
  apply word_read_unchanged
  intro i hi j hj same
  exact outside i hi (same ▸ inside j hj)

theorem written_body_frame {s : Cpu} {m : Mem} {dst addr : Address} {bytes : List (BitVec 8)}
    (writes : span (recordRegion s) dst bytes.length) (outside : ¬(recordRegion s).Contains addr) :
    (writeBytes m dst bytes).read addr = m.read addr := by
  induction bytes generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    change (writeBytes (m.write dst b) (dst+1#64) bs).read addr = _
    rw [ih]
    · apply Mem.read_write_ne
      intro eq
      apply outside
      rw [eq]
      simpa using writes 0 (by simp)
    · intro i hi
      rw [offset_add]
      exact writes (1+i) (by simp; omega)

theorem text_prefix_span {s : Cpu} (entry : Entry s) (large : 4 ≤ (count s).toNat) :
    span (textRegion s) (textStart s) 4 := by
  intro i hi
  have layout := entry.layout
  have offEq : offset s = BitVec.ofNat 64 (offset s).toNat := by simp
  have addrEq : textStart s + BitVec.ofNat 64 i = text s + BitVec.ofNat 64 ((offset s).toNat+i) := by
    unfold textStart
    calc
      _ = text s + BitVec.ofNat 64 (offset s).toNat + BitVec.ofNat 64 i :=
        congrArg (fun off => text s+off+BitVec.ofNat 64 i) offEq
      _ = _ := offset_add _ _ _
  rw [addrEq]
  exact offset_in entry.inputExtent (by change _ < (textSize s).toNat; omega)

theorem payload_of_short (s : Cpu) (short : (count s).toNat < 4) : payload (inputBytes s) = none := by
  have lengthEq := Discv5.Copy.X86_64.readBytes_length s.mem (textStart s) (count s).toNat
  change (inputBytes s).length = _ at lengthEq
  rcases hx : inputBytes s with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> try rfl
  simp [hx] at lengthEq
  omega

theorem outcome_of_payload (s : Cpu) :
    result s =
      match payload (inputBytes s) with
      | none => .invalidText
      | some sextets =>
        if EthLibBridge.zeroUnused sextets then
          if 24 + (groups sextets).length ≤ (size s).toNat then .decoded (groups sextets)
          else .smallBuffer
        else .invalidText :=
  EthLibBridge.strict_reference_agrees _ _

theorem decoded_fits {s : Cpu} {bytes : List (BitVec 8)} (h : result s = .decoded bytes) :
    24+bytes.length ≤ (size s).toNat := by
  rw [outcome_of_payload] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · rename_i fit
        cases h
        exact fit
      · contradiction
    · contradiction

set_option maxHeartbeats 2500000 in
theorem returned_frame {s : Cpu} (entry : Entry s) (addr : Address)
    (outside : ¬(recordRegion s).Contains addr) : (returnedMemory s).read addr = (initialSpills s).read addr := by
  have outsideStore {a : Address} {n : Nat} (grant : span (recordRegion s) a n) :
      ∀ i < n, addr ≠ a+BitVec.ofNat 64 i :=
    fun i hi same => outside (same ▸ grant i hi)
  cases resultGood : result s with
  | invalidText => simp [returnedMemory,resultGood]
  | smallBuffer => simp [returnedMemory,resultGood]
  | decoded bytes =>
    simp only [returnedMemory,resultGood]
    have fits := decoded_fits resultGood
    have payload := output_span entry (off:=24) (n:=bytes.length) (by omega)
    have metadata1 := output_span entry (off:=8) (n:=8) (by omega)
    have metadata2 := output_span entry (off:=16) (n:=8) (by omega)
    unfold canonicalOutput
    rw [writeN_outside _ _ _ _ _ (outsideStore metadata2),writeN_outside _ _ _ _ _ (outsideStore metadata1)]
    exact written_body_frame payload outside

end Discv5.ENRTextDecode.X86_64
