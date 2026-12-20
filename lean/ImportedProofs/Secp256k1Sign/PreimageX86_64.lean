import ImportedProofs.Secp256k1Sign.CopyLoaderX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect copySetup copy_setup_effect read8_to_octets)


open X86
open Crypto.X86_64 (byteView)
open Crypto.Baseline (Region)
open AES128GHASH.RV64 (octets)
open Crypto.HMACSHA256 (stackRegion)

def callerKey (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def callerChallenge (s : Cpu) : Region := ⟨s.regs.get .rsi, 63⟩
def callerEphemeral (s : Cpu) : Region := ⟨s.regs.get .rdx, 33⟩
def callerDestination (s : Cpu) : Region := ⟨s.regs.get .rcx, 32⟩
def output (s : Cpu) : Region := ⟨s.regs.get .r8, 64⟩

def inputBytes (s : Cpu) (r : Region) : Vector UInt8 r.bytes :=
  ⟨(octets (byteView s.mem) r.base r.bytes).toArray, by simp [octets]⟩

def inputs (s : Cpu) : Input :=
  ⟨inputBytes s (callerKey s), inputBytes s (callerChallenge s), inputBytes s (callerEphemeral s),
    inputBytes s (callerDestination s)⟩

theorem caller_key_bytes (s : Cpu) :
    (inputs s).privateKey.toList = octets (byteView s.mem) (s.regs.get .rdi) 32 := by
  simp [inputs, inputBytes, callerKey]

theorem caller_challenge_bytes (s : Cpu) :
    (inputs s).challenge.toList = octets (byteView s.mem) (s.regs.get .rsi) 63 := by
  simp [inputs, inputBytes, callerChallenge]

theorem caller_destination_bytes (s : Cpu) :
    (inputs s).destination.toList = octets (byteView s.mem) (s.regs.get .rcx) 32 := by
  simp [inputs, inputBytes, callerDestination]

theorem caller_ephemeral_bytes (s : Cpu) :
    (inputs s).ephemeralKey.toList = octets (byteView s.mem) (s.regs.get .rdx) 33 := by
  simp [inputs, inputBytes, callerEphemeral]


open X86
open AES128GHASH.RV64 (octets)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Hash.X86_64 (messageAt)
open Discv5.Bucket.X86_64 (writeN_outside)

private theorem octets_append (m : Arm64.Memory) (p : Val) (n k : Nat) :
    octets m p (n + k) = octets m p n ++ octets m (p + BitVec.ofNat 64 n) k := by
  simp only [octets, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

theorem digest_call_preimage (linked : LinkLayout) (base : Val) (s : Cpu) (input : Input)
    (live : s.ms = none)
    (outside : ∀ i < 155, ∀ j < 8,
      s.regs.get .rsp + BitVec.ofNat 64 i ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    (domain : octets (byteView s.mem) (s.regs.get .rsp) 27 =
      "discovery v5 identity proof".toUTF8.data.toList)
    (challenge : octets (byteView s.mem) (s.regs.get .rsp + 27#64) 63 = input.challenge.toList)
    (ephemeral : octets (byteView s.mem) (s.regs.get .rsp + 90#64) 33 = input.ephemeralKey.toList)
    (destination : octets (byteView s.mem) (s.regs.get .rsp + 123#64) 32 = input.destination.toList) :
    let call := Edge.digest.enter linked base (execute digestSetup s)
    (messageAt call 155).bytes = input.preimage ∧ call.regs.get .rcx = 0 := by
  let ready := execute digestSetup s
  let call := Edge.digest.enter linked base ready
  have setup := digest_setup_effect s live
  have stack := setup.retained .rsp (by decide) (by decide) (by decide) (by decide)
  have source : call.regs.get .rdi = s.regs.get .rsp := by
    simp only [call, Edge.enter, Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ .rdi by decide)]
    exact setup.source
  have frame (i : Nat) (within : i < 155) :
      call.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i) := by
    change (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) _).read _ = _
    rw [setup.memory, stack, Mem.writeSize, writeN_outside]
    exact outside i within
  have bytes : (messageAt call 155).bytes.data.toList = octets (byteView s.mem) (s.regs.get .rsp) 155 := by
    simp only [messageAt, List.toList_toArray, octets, byteView_read, source]
    apply List.map_congr_left
    intro i within
    rw [frame i (List.mem_range.mp within)]
  rw [show 155 = 123 + 32 by decide, octets_append,
    show 123 = 90 + 33 by decide, octets_append,
    show 90 = 27 + 63 by decide, octets_append] at bytes
  change (messageAt call 155).bytes.data.toList =
    ((octets (byteView s.mem) (s.regs.get .rsp) 27 ++ octets (byteView s.mem) (s.regs.get .rsp + 27#64) 63) ++
      octets (byteView s.mem) (s.regs.get .rsp + 90#64) 33) ++
      octets (byteView s.mem) (s.regs.get .rsp + 123#64) 32 at bytes
  rw [domain, challenge, ephemeral, destination] at bytes
  change (messageAt call 155).bytes = input.preimage ∧ call.regs.get .rcx = 0
  constructor
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa [Input.preimage, ByteArray.data_append, Vector.toList] using bytes
  · simp only [call, Edge.enter, Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ .rcx by decide)]
    exact setup.selector

end Discv5.IDSign.X86_64
