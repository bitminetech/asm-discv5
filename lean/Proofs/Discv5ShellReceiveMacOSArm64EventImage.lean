import Proofs.Discv5ShellReceiveMacOSArm64TransferExit
import Proofs.Discv5ShellReceiveARM64LinuxDatagramImage

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity tailPadding)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.ARM64 (Completed Granted Frame Preserved readEndpoint)

open Discv5.ShellReceive.ARM64.Linux
  (headerMemory header_payload_unchanged size_word kind_word endpoint_word idle_words
   event_words_disjoint payload_value payload_written)
open Discv5.ShellReceive (Event received padded_fit)
open Discv5.Bucket.ARM64 (read64_write64)
open Discv5.Copy.ARM64 (writeBytes_outside)

def PayloadBytes (m : Memory) (p : Address) (bs : List UInt8) : Prop :=
  ∀ i : Fin bs.length, m.read8 (p + BitVec.ofNat 64 (56 + i.val)) = bs[i].toBitVec

def EventImage (m : Memory) (p : Address) (e : Event) : Prop :=
  m.read64 p = BitVec.ofNat 64 e.size ∧ m.read64 (p + 8) = e.kind.toBitVec ∧
  match e with
  | .idle errno => m.read64 (p + 16) = errno.toBitVec
  | .datagram remote bs =>
      readEndpoint m (p + 16) = remote ∧
      m.read64 (p + 48) = BitVec.ofNat 64 bs.length ∧ PayloadBytes m p bs ∧
      ∀ i < tailPadding bs.length, m.read8 (p + BitVec.ofNat 64 (56 + bs.length + i)) = 0

theorem idle_image (m : Memory) (p : Address) (code : UInt64) :
    EventImage (idleBytes m p code.toBitVec) p (.idle code) :=
  idle_words m p code.toBitVec

theorem length_word (m : Memory) (p len : Address) :
    (headerMemory m p len).read64 (p + 48) = len := by
  have a := event_words_disjoint ((m.write64 (p + 48#64) len).write64 p (rounded len))
    p 1 48 8 (by decide) (by decide) (.inr (by decide))
  have b := event_words_disjoint (m.write64 (p + 48#64) len) p (rounded len)
    48 0 (by decide) (by decide) (.inr (by decide))
  simp only [BitVec.add_zero] at b
  exact a.trans (b.trans (read64_write64 _ _ _))

def paddedMemory (m : Memory) (p : Address) (n : Nat) :=
  m.writeBytes (p + BitVec.ofNat 64 (56+n)) (List.replicate (tailPadding n) 0)

theorem before_padding (m : Memory) (p : Address) (n j : Nat)
    (size : n ≤ packetCapacity) (fit : j < 56+n) :
    (paddedMemory m p n).cells (p + BitVec.ofNat 64 j) = m.cells (p + BitVec.ofNat 64 j) := by
  apply writeBytes_outside
  rintro ⟨i, hi, eq⟩
  rw [List.length_replicate] at hi
  have bound := Discv5.ShellReceive.tailPadding_lt n
  unfold packetCapacity at size
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at eq
  have nums := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
    Nat.mod_eq_of_lt (by omega : 56+n+i < 2^64)] at nums
  omega

theorem before_pad_word (m : Memory) (p : Address) (n j : Nat)
    (size : n ≤ packetCapacity) (fit : j+8 ≤ 56+n) :
    (paddedMemory m p n).read64 (p + BitVec.ofNat 64 j) = m.read64 (p + BitVec.ofNat 64 j) := by
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact before_padding _ _ _ _ size (by omega)

theorem zero_padding (m : Memory) (p : Address) (n i : Nat) (fit : i < tailPadding n) :
    (paddedMemory m p n).read8 (p + BitVec.ofNat 64 (56+n+i)) = 0 := by
  let data := List.replicate (tailPadding n) (0 : UInt8)
  have size : data.length = tailPadding n := List.length_replicate
  have h := payload_value m (p + BitVec.ofNat 64 (56+n)) data
    (by rw [size]; have := Discv5.ShellReceive.tailPadding_lt n; omega)
    ⟨i, by rwa [size]⟩
  rw [payload_written] at h
  simpa [paddedMemory, data, BitVec.ofNat_add, BitVec.add_assoc] using h

theorem packet_image (m : Memory) (p len : Address) (bs : List UInt8)
    (remote : Discv5.ENREndpoint.Endpoint)
    (fits : bs.length ≤ packetCapacity) (size : len.toNat = bs.length)
    (sender : readEndpoint m (p + 16) = remote) (data : PayloadBytes m p bs) :
    EventImage (paddedMemory (headerMemory m p len) p bs.length) p (.datagram remote bs) := by
  let hdr := headerMemory m p len
  let out := paddedMemory hdr p bs.length
  have word (j : Nat) (h : j+8 ≤ 56) :
      out.read64 (p + BitVec.ofNat 64 j) = hdr.read64 (p + BitVec.ofNat 64 j) :=
    before_pad_word hdr p bs.length j fits (by omega)
  have total := rounded_value len (by rw [size]; exact fits)
  rw [size] at total
  have totalWord : rounded len = BitVec.ofNat 64 (56 + bs.length + tailPadding bs.length) := by
    rw [← total, BitVec.ofNat_toNat]; rfl
  have endpoint (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 48) :
      out.read64 (p + BitVec.ofNat 64 j) = m.read64 (p + BitVec.ofNat 64 j) :=
    (word j (by omega)).trans (endpoint_word _ _ len _ lo hi)
  refine ⟨?_, (word 8 (by decide)).trans (kind_word m p len), ?_, ?_, ?_, zero_padding hdr p bs.length⟩
  · have first := word 0 (by decide)
    simp only [BitVec.add_zero] at first
    exact first.trans ((size_word _ _ _).trans totalWord)
  · unfold readEndpoint at sender ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at sender ⊢
    change Discv5.ENREndpoint.Endpoint.mk (out.read64 (p + BitVec.ofNat 64 16))
      (out.read64 (p + BitVec.ofNat 64 24)) (out.read64 (p + BitVec.ofNat 64 32))
      (out.read64 (p + BitVec.ofNat 64 40)) = _
    rw [endpoint 16 (by decide) (by decide), endpoint 24 (by decide) (by decide),
      endpoint 32 (by decide) (by decide), endpoint 40 (by decide) (by decide)]
    exact sender
  · refine (word 48 (by decide)).trans ((length_word m p len).trans ?_)
    rw [← size, BitVec.ofNat_toNat]; rfl
  · intro i
    have old := before_padding hdr p bs.length (56+i.val) fits (by have := i.isLt; omega)
    have unchanged : out.read8 (p + BitVec.ofNat 64 (56+i.val)) =
        hdr.read8 (p + BitVec.ofNat 64 (56+i.val)) := by
      unfold Memory.read8 out
      rw [old]
    have room := padded_fit fits
    exact unchanged.trans ((header_payload_unchanged m p len _ (by omega)
      (by have := i.isLt; omega)).trans (data i))

end Discv5.ShellReceive.MacOS.ARM64
