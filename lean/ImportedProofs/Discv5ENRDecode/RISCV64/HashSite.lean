import ImportedProofs.Discv5ENRDecode.RISCV64.HashStack

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace HashCall

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64
  (NativeEntry HashSchedule HashNativeRun HashReturn wrapperStack wrapperFrame hashReference hashMessage
    wrappedAddress hashObservations digestArgsBlock restoreBlock prefixBlock)
open Discv5.IDVerify.RISCV64
  (hashLayout hashPeer hashCallView hashCallMemory hashSetupSteps peerWindow peerWindow_length)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Rlp.Reference.Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {kind : Discv5.Hash.RISCV64.LinkedImage} {place : Placement}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}

open Discv5.Hash.RISCV64 (SameHashPublic KeccakAccess RawDigestLoans loanBefore loan_regs loan_memory
  OuterRaw keccakFootprintFor keccak_table_address message_valid saveLocations wrapperText)
open Crypto.Keccak256.RISCV64 (callMemory codeBytes instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Authority)
open Discv5.IDVerify.RISCV64 (HashCopyLoader hashCallMemory_octet hashCallMemory_exec hashCallMemory_read
  hashCallMemory_write hashCallView_project hash_call_platform)
variable {authority : Authority}


inductive Purpose
  | nodeID
  | signedContent

def Purpose.site : Purpose → Nat
  | .nodeID => 872
  | .signedContent => 966

def Purpose.src : Purpose → CPU → Addr
  | .nodeID, s => s.reg 11 + 376#64
  | .signedContent, s => s.reg 11 + 72#64

def Purpose.dst : Purpose → CPU → Addr
  | .nodeID, s => s.reg 12
  | .signedContent, s => s.reg 11 + 440#64

def Purpose.valid : Purpose → Nat → Prop
  | .nodeID, n => n = 64
  | .signedContent, n => n ≤ 304

variable {which : Purpose} {n : Nat}

theorem Purpose.bound (h : which.valid n) : n ≤ 304 := by
  cases which <;> simp only [Purpose.valid] at h <;> omega

structure At (linked : LinkedImage) (s : CPU) (which : Purpose) (n : Nat) (u : CPU) : Prop where
  valid : which.valid n
  pc : u.pc = hashAddress linked
  link : u.reg 1 = resumePC linked which.site
  sp : u.reg 2 = frameBase s
  src : u.reg 10 = which.src s
  len : u.reg 11 = BitVec.ofNat 64 n
  dst : u.reg 12 = which.dst s
  mode : u.reg 13 = 1#64

def template (linked : LinkedImage) (s : CPU) (which : Purpose) (n : Nat) : CPU :=
  { (((((s.put 1 (resumePC linked which.site)).put 2 (frameBase s)).put 10
    (which.src s)).put 11 (BitVec.ofNat 64 n)).put 12 (which.dst s)).put 13 1#64 with pc := hashAddress linked }

theorem template_at (linked : LinkedImage) (s : CPU) (valid : which.valid n) :
    At linked s which n (template linked s which n) := by
  refine ⟨valid, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) [template, CPU.put, CPU.reg, Vector.getElem_set_ne]

theorem At.same (a : At linked s which n u) (b : At linked s which n v) :
    SameHashPublic u v :=
  ⟨a.src.trans b.src.symm, a.len.trans b.len.symm, a.dst.trans b.dst.symm,
    by rw [a.mode, b.mode], a.sp.trans b.sp.symm, a.link.trans b.link.symm⟩

theorem At.count (a : At linked s which n u) : (u.reg 11).toNat = n := by
  have bound := Purpose.bound a.valid
  rw [a.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem At.scoped (a : At linked s which n u) (layout : TranslatedMemory) :
    At linked s which n (hashCallView layout u u) :=
  ⟨a.valid, a.pc, a.link, a.sp, a.src, a.len, a.dst, a.mode⟩

theorem At.effect (a : At linked s which n u) (b : Buffers s input size) (enough : 10240 ≤ size)
    (e : Effect u v) : AuthFrame s u v := by
  intro p child auth id
  apply e.frame
  · exact fun hit => child (wrapper_inside b a.sp p hit)
  · exact fun hit => child (inner_inside b a.sp p hit)
  · rw [output, a.dst]
    cases which with
    | nodeID => exact id
    | signedContent =>
      exact fun hit => auth (regionSlice_inside _ 440 32 (b.auth_valid enough) (by change _ ≤ 480; decide) p hit)

theorem At.resume (a : At linked s which n u) (e : Effect u v) :
    v.pc = resumePC linked which.site ∧ v.reg 10 = 0#64 ∧
    octets v.mem (which.dst s) 32 = (EthLib.Cryptography.Hash.Keccak.keccak256 (hashMessage u).bytes).toList := by
  have sel : u.reg 13 ≠ 0 := by rw [a.mode]; decide
  refine ⟨e.result.returns.trans a.link, e.result.status.trans ?_, ?_⟩
  · rw [hashReference, if_neg sel]; rfl
  · rw [← a.dst]; exact digest_bytes e.result sel

end HashCall

end Discv5.ENRDecode.RISCV64
