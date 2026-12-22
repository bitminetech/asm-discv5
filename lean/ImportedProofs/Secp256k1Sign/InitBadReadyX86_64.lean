import ImportedProofs.Secp256k1Sign.InitBadMappedX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

open Crypto.Secp256k1.PublicKey.X86_64 (constants returnSlot input Placement mulBase)
open Crypto.Baseline (Region)
local notation "workArea" => Crypto.Secp256k1.PublicKey.X86_64.frame
local notation "resultArea" => Crypto.Secp256k1.PublicKey.X86_64.output

variable {s : Cpu}

theorem Mounted.placement (m : Mounted s) : Placement keyBase keyAuth s := by
  constructor
  · rw [m.stack]; decide
  · rw [m.stack]; decide
  · intro off h
    change off ≤ 7760 + 0x1600 at h
    apply canonical_low
    change (2121728#64 + BitVec.ofNat 64 off).toNat < 2^47
    rw [location (by omega)]
    omega
  · intro r
    obtain ⟨_,hi,_⟩ := present (.multiply r)
    apply Nat.le_trans hi
    decide
  · intro q h
    change 2131112 ≤ q.toNat ∧ q.toNat < 2131480 at h
    change ¬ writable q
    unfold writable
    omega

theorem Mounted.ready (m : Mounted s) : KeyCall.CallResources keyBase keyAuth keyScope s := by
  obtain ⟨order,vals⟩ := constant_data (s := s) m.constant
  have ia : input s = ⟨131072,32⟩ := by rw [input,m.src]
  have ob : resultArea s = ⟨917600,33⟩ := by
    rw [Crypto.Secp256k1.PublicKey.X86_64.output,m.dst]
  have area : workArea s = ⟨916232,1264⟩ := by
    rw [Crypto.Secp256k1.PublicKey.X86_64.frame,m.stack]; rfl
  have slot : returnSlot s = ⟨917496,8⟩ := by rw [returnSlot,m.stack]
  refine ⟨?_,m.placement,vals,?_,scoped_auth,?_,?_,?_⟩
  · refine ⟨m.pc,m.live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,order,?_,
      by decide +kernel,m.loaded,code_authority⟩
    · rw [area]; apply read_area; decide
    · rw [area]; apply write_area; decide
    · rw [ia]; apply read_area; decide
    · rw [ob]; apply write_area; decide
    · rw [slot]; apply read_area; decide
    · apply read_area; decide +kernel
    · rw [area,ia]; apply separated; decide
    · rw [area,ob]; apply separated; decide
    · rw [area,slot]; apply separated; decide
    · rw [area]; apply separated; decide +kernel
    · rw [ia,ob]; apply separated; decide
    · rw [ob,slot]; apply separated; decide
    · rw [ob]; apply separated; decide +kernel
    · rw [m.back]; decide
  · constructor <;> unfold Region.Valid <;> decide +kernel
  · exact fun r i h => scoped_auth.exec _ ((code_authority r).code i h).2
  · intro i
    rw [m.dst]
    apply protected_byte
    change (917600#64 + BitVec.ofNat 64 i.val).toNat < 4194304
    rw [location (by omega)]
    omega
  · exact fun r t eq => outside r t (eq.trans m.back)

end Discv5.Init.X86_64.Example
