import ImportedProofs.Secp256k1Sign.RecordChangeRestoreARM64
import ImportedProofs.Secp256k1Sign.RecordChangeTravelARM64

namespace Discv5.RecordChange.ARM64.Recovery

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded

structure Loan (s : State) : Prop where
  save : SaveGrant s
  loaded : ImageLoaded (copyPC s) s.mem
  write : s.mem.canWrite (rootPtr s + 496) 1544 = true
  read : s.mem.canRead (tmpPtr s) 1544 = true
  dataOnly : ∀ a, Within (copyPC s) 48 a → ¬Within (rootPtr s + 496) 1544 a
  back : (s.pc + 184).toNat % 4 = 0
  outside : ¬Within (copyPC s) 48 (s.pc + 184)
  resume : s.mem.canExec (s.pc + 184) 4 = true

theorem Loan.grant {s t : State} {live : Address → Prop} (a : Loan s)
    (resident : Resident live s.mem t.mem) (active : t.status = .Running)
    (ip : t.pc = s.pc + 168) (stack : t.sp = s.sp - 96)
    (state : root t = rootPtr s) (tmp : buffer t = tmpPtr s) :
    Grant s.pc t := by
  refine ⟨active,ip,fun i => resident.fetch (a.loaded i),a.outside,?_,?_,?_,?_,
    a.save.text,?_,?_,?_,a.back,resident.canExec a.resume⟩
  · rw [state];exact resident.canWrite a.write
  · rw [tmp];exact resident.canRead a.read
  · rw [state];exact a.dataOnly
  · rw [tmp,state]
    intro q h bad
    obtain ⟨j,hj,eq⟩ := bad
    exact a.save.apart q ⟨496+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc];exact eq⟩ h
  · rw [tmp];exact a.save.dst
  · rw [state];exact a.save.src
  · rw [stack];exact a.save.aligned

end Discv5.RecordChange.ARM64.Recovery
