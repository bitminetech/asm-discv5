import ImportedProofs.Secp256k1Sign.RecordCopySpans

namespace Discv5.RecordBuild
open Discv5.Baseline (Address Region)
open Arm64 (Memory)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 1500000

def sigStart (work : Address) (x : Input) :=
  Envelope.record.dest work + BitVec.ofNat 64 (Envelope.record.bytes (payload x).length).length

def sigOff (x : Input) := 1808 + (Envelope.record.bytes (payload x).length).length

variable {x : Input} {work state : Address} {sig : ByteArray} {m : Memory}

theorem sig_start (work : Address) (x : Input) : sigStart work x = work + BitVec.ofNat 64 (sigOff x) := by
  rw [sigStart,sigOff,BitVec.ofNat_add,← BitVec.add_assoc];rfl

theorem sig_geometry (space : Space state work) (fits : (payload x).length ≤ 233) :
    Slice ⟨work,2112⟩ ⟨work + 1712,64⟩ ∧
    Slice ⟨work,2112⟩ ⟨sigStart work x,66⟩ ∧
    (sigStart work x).toNat + 66 < 2^64 ∧
    (⟨work+1712,64⟩ : Region).Disjoint ⟨sigStart work x,66⟩ := by
  have room := space.workValid
  have bound := (Envelope.record.bounds fits).2.2.1
  have lo : 1808 ≤ sigOff x := by unfold sigOff;omega
  have hi : sigOff x ≤ 1811 := by unfold sigOff;omega
  rw [sig_start]
  refine ⟨window_slice (start := 1712) room (by decide) (by decide),
    window_slice room (by omega) (by omega),?_⟩
  rw [offset_nat (by omega : work.toNat + sigOff x < 2^64)]
  refine ⟨by omega,?_⟩
  intro q a b
  simp only [Region.Contains,show (1712 : Address) = BitVec.ofNat 64 1712 from rfl,
    offset_nat (by omega : work.toNat + sigOff x < 2^64),
    offset_nat (by omega : work.toNat + 1712 < 2^64)] at a b
  omega

structure SigInput (work : Address) (x : Input) (sig : ByteArray) (m : Memory) : Prop where
  fits : (payload x).length ≤ 233
  length : sig.size = 64
  signedBytes : Buffer m (work+1712) (unpack sig)
  prior : Buffer m work (payload x)
  header : Buffer m (Envelope.record.dest work) (Envelope.record.bytes (payload x).length)

theorem SigInput.raw (ready : SigInput work x sig m) :
    octets m (work+1712) 64 = sig.data.toList := by
  have raw := ready.signedBytes.as_octets
  have len : (unpack sig).length = 64 := by simpa [unpack] using ready.length
  rw [len] at raw
  simpa [unpack,List.map_map,Function.comp_def] using raw

theorem SigInput.size (ready : SigInput work x sig m) : (field sig.data.toList).length = 66 :=
  signature_size _ (by simpa [unpack] using ready.length)

structure SigWritten (state work : Address) (x : Input) (sig : ByteArray) (m t : Memory) : Prop where
  kept : StateKept m t state
  prior : Buffer t work (payload x)
  front : Buffer t (Envelope.record.dest work) (Envelope.record.front (payload x).length (unpack sig))
  next : sigStart work x + BitVec.ofNat 64 (field sig.data.toList).length =
    Envelope.record.cursor work (payload x).length

theorem SigInput.encoded (ready : SigInput work x sig m) (space : Space state work) :
    SigWritten state work x sig m (m.writeBytes (sigStart work x) (field sig.data.toList)) := by
  have bound := (Envelope.record.bounds ready.fits).2.2.1
  have size := ready.size
  have lo : 1808 ≤ sigOff x := by unfold sigOff;omega
  have hi : sigOff x ≤ 1811 := by unfold sigOff;omega
  have fits := ready.fits
  refine ⟨?_,?_,ready.header.append (by omega),?_⟩
  · rw [sig_start]
    exact space.kept _ _ _ (by omega)
  · rw [sig_start]
    exact Envelope.preserve_prefix ready.prior (by omega) (by omega)
  · rw [sig_start,size,BitVec.add_assoc,← BitVec.ofNat_add]
    simp [Envelope.cursor,Envelope.start,Envelope.amount,Envelope.offset,sigOff]

end Discv5.RecordBuild
