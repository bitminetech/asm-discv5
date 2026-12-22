import ImportedProofs.Secp256k1Sign.WhoPosted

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

variable {i : Input} {j : Fin 32} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

open RequestDispatch (Space Patch Store)
open Copy.ARM64 (readBytes_length read_written writeBytes_outside)
open Bucket.ARM64 (wordBytes write64_bytes)
variable {code : Address → Prop} {out : PacketEncode.Output}

def marked (i : Input) (j : Nat) (m : Memory) := m.write8 (request i j + 124) 2

def stamped (i : Input) (j : Nat) (m : Memory) :=
  (marked i j m).write64 (request i j + 128) ((marked i j m).read64 (i.layout.scratch.base + 24) + 1000)

theorem mark_byte (i : Input) (j : Fin 32) (m : Memory) :
    Patch i.layout code m (marked i j.val m) j 124 1 2 := by
  constructor
  · intro b hb
    have eq : b = 0 := by omega
    subst b
    change (m.write8 (request i j.val + 124) 2).read8 (request i j.val + 124 + 0#64) = 2
    simp [Memory.write8,Memory.read8]
  · intro q _ miss
    have off : q ≠ request i j.val + 124 := by
      have ne := miss 0 (by decide)
      rw [BitVec.add_zero] at ne
      exact ne
    simp only [marked,Memory.read8,Memory.write8,if_neg off]

theorem deadline_word (m : Memory) (a v : Address) :
    Store i.layout code m (m.write64 a v) a 8 v := by
  rw [write64_bytes]
  constructor
  · intro b hb
    have index : b < (wordBytes v).length := hb
    have read := read_written m a (wordBytes v) (by change 8 ≤ 2^64; decide)
    rw [← Reply.read_index _ _ _ _ index]
    apply Eq.trans (List.getElem_of_eq read (by rwa [readBytes_length]))
    interval_cases b <;> rfl
  · intro q _ miss
    apply Crypto.ARM64.Imported.read8_of_cell
    exact writeBytes_outside _ _ _ _ (fun ⟨b,hb,eq⟩ => miss b hb eq)

theorem Sealed.stamp (h : Sealed i k out m) (g : Space i.layout i.send code)
    (input : i.Valid) (w : waiting i = some j.val) (c : RequestsResend.Counts i.layout i.mem)
    (queue : QueueResult i.mem m i.layout i.send out.wire)
    (copy : RequestDispatch.Copied i.layout code (request i j.val + 112) i.layout.nonce.base 12 m n) :
    Posted i j k out m (stamped i j.val n) :=
  h.post g input w c queue copy (mark_byte i j n)
    (deadline_word (i := i) (marked i j.val n) (request i j.val + 128) _)

end Discv5.OnWhoareyou
