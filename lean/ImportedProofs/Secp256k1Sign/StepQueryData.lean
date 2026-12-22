import ImportedProofs.Secp256k1Sign.StepArguments
import ImportedProofs.Discv5LookupAdvance.Record

namespace Discv5.Step

open RecordBuild.Change (ReadByte window)

set_option maxRecDepth 35000
set_option maxHeartbeats 4100000

/-- Pack the bytes of a lookup target from least to most significant. -/
def packTarget (byte : Nat → BitVec 8) : (n : Nat) → BitVec (8*n)
  | 0 => 0#0
  | n+1 => byte n ++ packTarget byte n

theorem packTarget_octet (byte : Nat → BitVec 8) (n j : Nat) (hj : j < n) :
    (packTarget byte n).extractLsb' (j*8) 8 = byte j := by
  induction n with
  | zero => omega
  | succ n ih =>
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [packTarget,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,BitVec.getLsbD_append]
    have fits : j * 8 + k < 8 * (n+1) := by omega
    simp only [hk,fits,decide_true,Bool.true_and]
    by_cases eq : n = j
    · subst j
      rw [if_neg (by omega),show n * 8 + k - 8 * n = k by omega]
    · have prev := congrArg (fun x : BitVec 8 => x.getLsbD k) (ih (by omega))
      simp only [BitVec.getLsbD_extractLsb'] at prev
      rw [if_pos (by omega)]
      simpa [hk] using prev

def queryId (target : Vector UInt8 32) : LogDistance.NodeId :=
  packTarget (fun n => (target[31-n]'(by omega)).toBitVec) 32

theorem queryId_byte (target : Vector UInt8 32) (n : Nat) (hn : n < 32) :
    LookupAdvance.targetByte (queryId target) n = target[n].toBitVec := by
  unfold LookupAdvance.targetByte queryId
  rw [packTarget_octet _ _ _ (by omega)]
  simp [show 31 - (31-n) = n by omega]

variable {m : ReadByte} {load : Word → Word} {buf : OnDatagram.Buffers}
  {arg : Word} {size : Nat} {target : Vector UInt8 32}

theorem Arguments.query_data (h : Arguments m load buf arg size (.lookup target)) :
    arg = buf.event+16 ∧ 48 ≤ size ∧
    ∀ j < 32, m (arg+BitVec.ofNat 64 j) = LookupAdvance.targetByte (queryId target) j := by
  cases h with
  | change _ _ _ impossible => cases impossible
  | query ptr fit data =>
    refine ⟨ptr,fit,?_⟩
    intro j hj
    rw [queryId_byte _ j hj]
    exact data ⟨j,hj⟩

end Discv5.Step
