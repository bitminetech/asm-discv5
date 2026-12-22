import ImportedProofs.Secp256k1Sign.WhoFlow

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset seed_regions cursor_inside slot_inside session_inside cursor_sessions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2000000
set_option maxRecDepth 34000

variable {i : Input} {j : Nat} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

open SendMessage (WordEffect HeaderEffect HeaderAt header_effect header_inside)

/-- Three aligned stores in wrapper order. -/
def initialise (m : Memory) (a : Address) (cap : Nat) :=
  ((m.write64 (a + 16) 0).write64 a (BitVec.ofNat 64 cap)).write64 (a + 8) 24

theorem store_word_effect (m : Memory) (a value : Address) :
    WordEffect (held i) m (m.write64 a value) a value := by
  refine ⟨Discv5.Bucket.ARM64.read64_write64 _ _ _,?_⟩
  intro q _ off
  exact Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ (fun b eq => off ⟨b.val,b.isLt,eq⟩)

theorem initialise_effect {a : Address} {cap : Nat} (grant : ∀ q, HeaderAt a q → held i q) :
    HeaderEffect (held i) m (initialise m a cap) a cap 0 := by
  unfold initialise
  have first := store_word_effect (i := i) m (a+16) 0
  have second := store_word_effect (i := i) (m.write64 (a+16) 0) a (BitVec.ofNat 64 cap)
  exact header_effect grant first (by rw [show a + 0 = a from BitVec.add_zero a]; exact second) (store_word_effect _ _ _)

structure Comparing (i : Input) (pt : Vector UInt8 33) (k : SessionKeys) (sig : ByteArray)
    (m : Memory) : Prop extends ReadyAttach i pt k sig m where
  desc : PacketEncode.Descriptor m (recordHeader i).base 324 0
  remote : m.read64 (i.layout.scratch.base + 224) = remoteSequence i
  localSeq : m.read64 (i.layout.state + 104) = sequence i

theorem ReadyAttach.compare (h : ReadyAttach i pt k sig m) (v : i.layout.Valid i.send)
    (writes : n = ((m.write64 (i.layout.header.base + 216) 0).write64
      (i.layout.header.base + 200) 324).write64 (i.layout.header.base + 208) 24) :
    Comparing i pt k sig n := by
  have made : n = initialise m (recordHeader i).base 324 := by
    change n = ((m.write64 (i.layout.header.base + 200 + 16) 0).write64
      (i.layout.header.base + 200) 324).write64 (i.layout.header.base + 200 + 8) 24
    rw [BitVec.add_assoc,BitVec.add_assoc]
    exact writes
  rw [made]
  obtain ⟨state,data,desc⟩ := h.header.descriptor h.state v
    (initialise_effect (cap := 324) (record_grant v))
  exact ⟨⟨state,data⟩,desc,(state.sequences v).1,(state.sequences v).2⟩

structure ForMessage (i : Input) (pt : Vector UInt8 33) (k : SessionKeys) (sig : ByteArray)
    (m : Memory) : Prop where
  state : SessionState i k m (afterNonce i)
  header : HandshakeHeader i pt sig m

theorem Comparing.skip (h : Comparing i pt k sig m) (no : older i = false) :
    ForMessage i pt k sig m := ⟨h.state,h.header.skip no h.desc⟩

theorem Comparing.attach (h : Comparing i pt k sig m) (v : i.layout.Valid i.send)
    (valid : i.Valid) (yes : older i = true)
    (copy : Move i (m.write64 (i.layout.header.base + 216) (m.read64 (i.layout.state + 184)))
      n (recordTarget i) (i.layout.state + 192)) : ForMessage i pt k sig n := by
  have store := store_word_effect (i := i) m ((recordHeader i).base + 16) (m.read64 (i.layout.state + 184))
  have addr : (recordHeader i).base + 16 = i.layout.header.base + 216 := by
    change i.layout.header.base + 200 + 16 = _
    rw [BitVec.add_assoc]; rfl
  rw [← addr] at copy
  obtain ⟨next,head⟩ := h.header.attach h.state v valid yes h.desc store copy
  exact ⟨next,head⟩

end Discv5.OnWhoareyou
