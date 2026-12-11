import ImportedProofs.Discv5ChallengeNew.ARM64.FieldsMemory

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
open Discv5.Reseed.ARM64 (frameMem)
set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

def savedId (s : State) : List Byte :=
  Copy.ARM64.readBytes s.mem (senderAddress s) 32

def savedEndpoint (s : State) : List Byte :=
  Copy.ARM64.readBytes s.mem (endpointAddress s) 32

def savedTime (s : State) : List Byte :=
  Discv5.Bucket.ARM64.wordBytes ((input s).clock + 1#64)

def drawn (s : State) (counter : Word) : List Byte :=
  (draw16 (input s).randomKey counter).toList.map UInt8.toBitVec

def savedNonce (s : State) : List Byte :=
  (input s).nonce.toList.map UInt8.toBitVec

def sealedSeq (s : State) : List Byte :=
  StoreBE.encode (knownSequence (input s)) 8

theorem drawn_length (s : State) (counter : Word) : (drawn s counter).length = 16 := by simp [drawn]
theorem drawn_byte (s : State) (counter : Word) {j : Nat} (h : j < 16) :
    (drawn s counter)[j]! = (Random.Reference.outputByte (input s).randomKey counter j).toBitVec := by
  rw [getElem!_pos (drawn s counter) j (by rwa [drawn_length])]
  simp [drawn, draw16]

theorem nonce_list (s : State) : Copy.ARM64.readBytes s.mem (nonceAddress s) 12 = savedNonce s := by
  rw [normal_bytes]
  apply List.ext_getElem (by simp [savedNonce])
  intro i h1 h2
  rw [List.getElem_ofFn]
  simp [savedNonce, input, List.getElem_map, UInt8.toBitVec_ofBitVec]

theorem constant_list {s : State} {sha calls} (entry : Entry s sha calls) :
    Copy.ARM64.readBytes s.mem (protocolAddress s.pc) 6 = Image.protocol := by
  rw [normal_bytes]
  apply List.ext_getElem (by rw [List.length_ofFn]; decide)
  intro i h1 h2
  rw [List.getElem_ofFn, ← getElem!_pos Image.protocol i h2]
  exact entry.constant ⟨i, by simpa [Image.protocol] using h2⟩

theorem append_draw {s : State} {sha calls off} {before after : Memory} (entry : Entry s sha calls)
    {prefixBytes : List Byte} (length : prefixBytes.length = off) (fit : off+16≤136)
    (filled : BytesAt before (challenge s) prefixBytes) (draw : DrawResult s before after off)
    (footprint : ∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
      ¬(regionSlice (slotLoan s) off 16).Contains p → after.cells p = before.cells p) :
    BytesAt after (challenge s) (prefixBytes ++ drawn s (before.read64 (counterAddress s))) := by
  apply BytesAt.combine (filled.transfer _)
  · intro j h
    have bound : j < 16 := by rwa [drawn_length] at h
    rw [length, BitVec.add_assoc, ← BitVec.ofNat_add, draw.bytes j bound, drawn_byte _ _ bound]
  · intro j h
    have smaller : j < off := length ▸ h
    exact footprint _ (slot_at_no_stack entry (by omega) (off := 0) (n := 608) (by decide))
      (slot_at_no_counter entry (by omega)) (slot_offset_outside entry (by omega) fit (.inl smaller))

theorem bytes_from_read {m : Memory} {p : Word} {data : List Byte} {size : Nat}
    (length : data.length = size) (read : m.readBytes p size = data) : BytesAt m p data := by
  rw [reads_equal, ← length] at read
  rw [← read]
  exact bytesAt_readBytes _ _ _

structure TranscriptData (s : State) (out : Memory) (a b v c d e w f g h : Memory) : Prop where
  sender : a = (frameMem s 96#64).writeBytes (challenge s) (savedId s)
  endpoint : b = a.writeBytes (challenge s + 32#64) (savedEndpoint s)
  time : v = b.writeBytes (challenge s + 64#64) (savedTime s)
  iv : DrawResult s v c 72
  ivFrame : ∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
      ¬(regionSlice (slotLoan s) 72 16).Contains p → c.cells p = v.cells p
  protocol : d = c.writeBytes (challenge s + 88#64) Image.protocol
  nonce : e = (d.writeBytes (challenge s + 94#64) [0, 1, 1]).writeBytes (challenge s + 97#64) (savedNonce s)
  size : w = e.writeBytes (challenge s + 109#64) [0, 24]
  draw : DrawResult s w f 111
  nonceFrame : ∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
    ¬(regionSlice (slotLoan s) 111 16).Contains p → f.cells p = w.cells p
  lookupFrame : ∀ p, ¬(findStack s).Contains p → g.cells p = f.cells p
  seqFrame : ∀ p, ¬(sequenceLoan s).Contains p → h.cells p = g.cells p
  sequence : h.readBytes (sequenceLoan s).base 8 = sealedSeq s
  final : out = h

theorem canonical_transcript {s t : State} {trace : List InstructionObservation} {sha calls}
    (entry : Entry s sha calls) (stage : CallStages s t trace) :
    ∃ a b v c d e w f g h, TranscriptData s t.mem a b v c d e w f g h := by
  obtain ⟨a, b, c, d, e, f, g, h, am, bm, cm, iv, keepC, dm, em, fm, nonce, keepF, keepG,
    keepH, seq, endMem, aframe, cframe, dframe⟩ := stage.transfers
  have sender := source_bytes entry (frame_mem entry) (r := senderBytes s) (by simp [dataRegions])
    (by change 32≤32; decide)
  have endpoint := source_bytes entry aframe (r := endpointBytes s) (by simp [dataRegions])
    (by change 32≤32; decide)
  have protocol := source_bytes entry cframe (r := protocolBytes s.pc) (by simp [dataRegions])
    (by change 6≤6; decide)
  have hframe := dframe.writeBytes_slot (off := 94) entry [0, 1, 1] (by decide)
  have nonceSource := source_bytes entry hframe (r := nonceBytes s) (by simp [dataRegions])
    (by change 12≤12; decide)
  change Copy.ARM64.readBytes (frameMem s 96#64) (senderAddress s) 32 = savedId s at sender
  change Copy.ARM64.readBytes a.mem (endpointAddress s) 32 = savedEndpoint s at endpoint
  change Copy.ARM64.readBytes c.mem (protocolAddress s.pc) 6 =
    Copy.ARM64.readBytes s.mem (protocolAddress s.pc) 6 at protocol
  change Copy.ARM64.readBytes (d.mem.writeBytes (challenge s + 94#64) [0, 1, 1]) (nonceAddress s) 12 =
    Copy.ARM64.readBytes s.mem (nonceAddress s) 12 at nonceSource
  rw [constant_list entry] at protocol
  rw [nonce_list s] at nonceSource
  rw [sender] at am
  rw [endpoint] at bm
  rw [Discv5.Bucket.ARM64.write64_bytes] at cm
  change (runDecoded firstDrawCode b).mem =
    b.mem.writeBytes (challenge s + 64#64) (savedTime s) at cm
  rw [protocol] at dm
  rw [nonceSource] at em
  exact ⟨_, _, _, _, _, _, _, _, _, _, am, bm, cm, iv, keepC, dm, em, fm, nonce, keepF,
    keepG, keepH, seq, endMem⟩

theorem transcript_counters {s : State} {out a b v c d e w f g h : Memory} {sha calls}
    (entry : Entry s sha calls) (data : TranscriptData s out a b v c d e w f g h) :
    v.read64 (counterAddress s) = (input s).randomCounter ∧
    w.read64 (counterAddress s) = (input s).randomCounter + 1#64 ∧
    out.read64 (counterAddress s) = (reference (input s)).randomCounter := by
  have nId : (savedId s).length = 32 := Copy.ARM64.readBytes_length _ _ _
  have nEndpoint : (savedEndpoint s).length = 32 := Copy.ARM64.readBytes_length _ _ _
  have nTime : (savedTime s).length = 8 := rfl
  have nProto : Image.protocol.length = 6 := rfl
  have nNonce : (savedNonce s).length = 12 := by simp [savedNonce]
  have counter0 := (counter_after_slot entry (frameMem s 96#64) 0 (savedId s) (by omega)).trans
    (counter_after_save entry)
  have counterA : a.read64 (counterAddress s) = (input s).randomCounter := by
    rw [data.sender]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using counter0
  have counterB : b.read64 (counterAddress s) = (input s).randomCounter := by
    rw [data.endpoint]
    exact (counter_after_slot entry a 32 (savedEndpoint s) (by omega)).trans counterA
  have started0 : v.read64 (counterAddress s) = (input s).randomCounter := by
    rw [data.time]
    exact (counter_after_slot entry b 64 (savedTime s) (by omega)).trans counterB
  have counterC := data.iv.counter.trans (congrArg (· + 1#64) started0)
  have counterD : d.read64 (counterAddress s) = (input s).randomCounter + 1#64 := by
    rw [data.protocol]
    exact (counter_after_slot entry c 88 Image.protocol (by omega)).trans counterC
  have counterE : e.read64 (counterAddress s) = (input s).randomCounter + 1#64 := by
    rw [data.nonce]
    exact (counter_after_slot entry _ 97 (savedNonce s) (by omega)).trans
      ((counter_after_slot entry d 94 [0, 1, 1] (by decide)).trans counterD)
  have started1 : w.read64 (counterAddress s) =
      (input s).randomCounter + 1#64 := by
    rw [data.size]
    exact (counter_after_slot entry e 109 [0, 24] (by decide)).trans counterE
  have counterF := data.draw.counter.trans (congrArg (· + 1#64) started1)
  have counterG : g.read64 (counterAddress s) = f.read64 (counterAddress s) :=
    counter_after_cells entry (fun p inside => data.lookupFrame p (fun hit => entry.stackCounter p
      ⟨find_stack_inside entry hit, inside⟩))
  have counterH : h.read64 (counterAddress s) = g.read64 (counterAddress s) :=
    counter_after_cells entry (fun p inside => data.seqFrame p (fun hit => entry.slotCounter p
      ⟨Crypto.HMACSHA256.regionSlice_inside _ 127 8 entry.slotValid (by change 127+8≤136; decide) p hit,
        inside⟩))
  refine ⟨started0, started1, ?_⟩
  rw [data.final, counterH, counterG, counterF]
  exact BitVec.add_assoc _ _ _

def prefix64 (s : State) : List Byte := savedId s ++ savedEndpoint s
def prefix72 (s : State) : List Byte := prefix64 s ++ savedTime s
def prefix88 (s : State) : List Byte := prefix72 s ++ drawn s (input s).randomCounter
def prefix94 (s : State) : List Byte := prefix88 s ++ Image.protocol
def prefix97 (s : State) : List Byte := prefix94 s ++ [0, 1, 1]
def prefix109 (s : State) : List Byte := prefix97 s ++ savedNonce s
def prefix111 (s : State) : List Byte := prefix109 s ++ [0, 24]
def prefix127 (s : State) : List Byte := prefix111 s ++ drawn s ((input s).randomCounter + 1#64)

@[simp] theorem len_prefix64 (s : State) : (prefix64 s).length = 64 := by
  simp [prefix64, savedId, savedEndpoint, Copy.ARM64.readBytes_length]
@[simp] theorem len_prefix72 (s : State) : (prefix72 s).length = 72 := by
  simp [prefix72, savedTime, Discv5.Bucket.ARM64.wordBytes]
@[simp] theorem len_prefix88 (s : State) : (prefix88 s).length = 88 := by simp [prefix88, drawn_length]
@[simp] theorem len_prefix94 (s : State) : (prefix94 s).length = 94 := by simp [prefix94, Image.protocol]
@[simp] theorem len_prefix97 (s : State) : (prefix97 s).length = 97 := by simp [prefix97]
@[simp] theorem len_prefix109 (s : State) : (prefix109 s).length = 109 := by simp [prefix109, savedNonce]
@[simp] theorem len_prefix111 (s : State) : (prefix111 s).length = 111 := by simp [prefix111]
@[simp] theorem len_prefix127 (s : State) : (prefix127 s).length = 127 := by simp [prefix127, drawn_length]

theorem transcript_header {s : State} {out a b v c d e w f g h : Memory} {sha calls}
    (entry : Entry s sha calls) (data : TranscriptData s out a b v c d e w f g h)
    (started0 : v.read64 (counterAddress s) = (input s).randomCounter) :
    BytesAt c (challenge s) (prefix88 s) := by
  have nId : (savedId s).length = 32 := Copy.ARM64.readBytes_length _ _ _
  have nEndpoint : (savedEndpoint s).length = 32 := Copy.ARM64.readBytes_length _ _ _
  have nTime : (savedTime s).length = 8 := rfl
  have nProto : Image.protocol.length = 6 := rfl
  have nNonce : (savedNonce s).length = 12 := by simp [savedNonce]
  have aBytes : BytesAt a (challenge s) (savedId s) := by
    rw [data.sender]
    exact wordsAt_write _ _ _ (by omega)
  have bBytes : BytesAt b (challenge s) (prefix64 s) := by
    rw [data.endpoint]
    simpa only [nId] using append_slot entry aBytes (back := (savedEndpoint s)) (by change 32+32≤136; decide)
  have cPre : BytesAt v (challenge s) (prefix72 s) := by
    rw [data.time]
    simpa only [len_prefix64 s] using append_slot entry bBytes (back := (savedTime s)) (by change 64+8≤136; decide)
  have cBytes : BytesAt c (challenge s) (prefix88 s) := by
    have bytes := append_draw entry (len_prefix72 s) (by decide) cPre data.iv data.ivFrame
    rwa [started0] at bytes
  exact cBytes

theorem transcript_nonce {s : State} {out a b v c d e w f g h : Memory} {sha calls}
    (entry : Entry s sha calls) (data : TranscriptData s out a b v c d e w f g h)
    (cBytes : BytesAt c (challenge s) (prefix88 s)) :
    BytesAt w (challenge s) (prefix111 s) := by
  have nId : (savedId s).length = 32 := Copy.ARM64.readBytes_length _ _ _
  have nEndpoint : (savedEndpoint s).length = 32 := Copy.ARM64.readBytes_length _ _ _
  have nTime : (savedTime s).length = 8 := rfl
  have nProto : Image.protocol.length = 6 := rfl
  have nNonce : (savedNonce s).length = 12 := by simp [savedNonce]
  have dBytes : BytesAt d (challenge s) (prefix94 s) := by
    rw [data.protocol]
    simpa only [len_prefix88 s] using append_slot entry cBytes (back := Image.protocol) (by rw [len_prefix88 s, nProto]; decide)
  have tag := append_slot entry dBytes (back := [0, 1, 1]) (by rw [len_prefix94 s]; decide)
  have eBytes : BytesAt e (challenge s) (prefix109 s) := by
    rw [data.nonce]
    have tagAt : BytesAt (d.writeBytes (challenge s + 94#64) [0, 1, 1]) (challenge s) (prefix97 s) := by
      simpa only [len_prefix94 s] using tag
    simpa only [len_prefix97 s] using append_slot entry tagAt (back := savedNonce s) (by rw [len_prefix97 s, nNonce]; decide)
  have fPre : BytesAt w (challenge s) (prefix111 s) := by
    rw [data.size]
    simpa only [len_prefix109 s] using append_slot entry eBytes (back := [0, 24]) (by rw [len_prefix109 s]; decide)
  exact fPre

theorem transcript_suffix {s : State} {out a b v c d e w f g h : Memory} {sha calls}
    (entry : Entry s sha calls) (data : TranscriptData s out a b v c d e w f g h)
    (started1 : w.read64 (counterAddress s) = (input s).randomCounter + 1#64)
    (fPre : BytesAt w (challenge s) (prefix111 s)) :
    BytesAt out (challenge s) (prefix127 s ++ sealedSeq s) := by
  have fBytes : BytesAt f (challenge s) (prefix127 s) := by
    have bytes := append_draw entry (len_prefix111 s) (by decide) fPre data.draw data.nonceFrame
    rwa [started1] at bytes
  have gBytes : BytesAt g (challenge s) (prefix127 s) := fBytes.transfer fun j hj => by
    rw [len_prefix127] at hj
    exact data.lookupFrame _ (slot_at_no_stack entry (off := 512) (n := 96) (by omega) (by decide))
  have hPrefix : BytesAt h (challenge s) (prefix127 s) := gBytes.transfer fun j hj => by
    rw [len_prefix127] at hj
    exact data.seqFrame _ (slot_offset_outside entry (off := 127) (n := 8) (by omega) (by decide) (.inl (by omega)))
  have hSeq : BytesAt h (challenge s + BitVec.ofNat 64 (prefix127 s).length) (sealedSeq s) := by
    rw [len_prefix127 s]
    exact bytes_from_read (StoreBE.encode_length _ _) data.sequence
  rw [data.final]
  exact hPrefix.combine hSeq

private theorem merge_protocol :
    Image.protocol ++ [0, 1, 1] =
      [0x64#8, 0x69#8, 0x73#8, 0x63#8, 0x76#8, 0x35#8, 0#8, 1#8, 1#8] := by decide +kernel

private theorem layout_append (source endpoint time iv nonce idNonce sequence : List Byte) :
    (((((((source ++ endpoint ++ time ++ iv ++ Image.protocol) ++ [0, 1, 1]) ++ nonce) ++
      [0, 24]) ++ idNonce) ++ sequence)) =
    (source ++ endpoint ++ time) ++
      (iv ++ [0x64#8, 0x69#8, 0x73#8, 0x63#8, 0x76#8, 0x35#8, 0#8, 1#8, 1#8] ++ nonce ++
        [0#8, 24#8] ++ idNonce ++ sequence) := by
  rw [List.append_assoc (source ++ endpoint ++ time ++ iv) Image.protocol [0, 1, 1], merge_protocol]
  simp only [List.append_assoc]
  rfl

theorem final_bytes_layout (s : State) :
    prefix127 s ++ sealedSeq s =
      (savedId s ++ savedEndpoint s ++ savedTime s) ++ (reference (input s)).clear :=
  layout_append (savedId s) (savedEndpoint s) (savedTime s) (drawn s (input s).randomCounter)
    (savedNonce s) (drawn s ((input s).randomCounter + 1#64)) (sealedSeq s)

theorem transcript_bytes {s : State} {out a b v c d e w f g h : Memory} {sha calls}
    (entry : Entry s sha calls) (data : TranscriptData s out a b v c d e w f g h)
    (started0 : v.read64 (counterAddress s) = (input s).randomCounter)
    (started1 : w.read64 (counterAddress s) = (input s).randomCounter + 1#64) :
    BytesAt out (challenge s) ((savedId s ++ savedEndpoint s ++ savedTime s) ++ (reference (input s)).clear) := by
  rw [← final_bytes_layout]
  exact transcript_suffix entry data started1 (transcript_nonce entry data (transcript_header entry data started0))

theorem serial_bytes {s t : State} {trace : List InstructionObservation} {sha calls}
    (entry : Entry s sha calls) (stage : CallStages s t trace) :
    BytesAt t.mem (challenge s) ((savedId s ++ savedEndpoint s ++ savedTime s) ++ (reference (input s)).clear) ∧
      t.mem.read64 (counterAddress s) = (reference (input s)).randomCounter := by
  obtain ⟨a, b, v, c, d, e, w, f, g, h, data⟩ := canonical_transcript entry stage
  obtain ⟨count0, count1, result⟩ := transcript_counters entry data
  exact ⟨transcript_bytes entry data count0 count1, result⟩

end Discv5.ChallengeNew.ARM64
