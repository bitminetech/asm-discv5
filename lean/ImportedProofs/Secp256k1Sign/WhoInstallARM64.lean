import ImportedProofs.Secp256k1Sign.WhoPutARM64
import ImportedProofs.Secp256k1Sign.WhoCachePublic

namespace Discv5.OnWhoareyou.ARM64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.ARM64 (table slotData slotAddress context request endpointBytes needle endpoint readSlot)
open Arm64 (State)
open DeriveKeys.ARM64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {j : Nat}
  {i : Input} {k : SessionKeys} {s t : State}

open SessionPut.ExpectedARM64 (EntryPolicy PublicInputs Completed)

theorem put_scan (args : PutArgs i j s) (data : Cache i j s.mem) :
    ScanPublic (SessionFind.ARM64.request s) (endpointBytes s) (slotData s) i := by
  have id : SessionFind.ARM64.request s = field s.mem (OnWhoareyou.request i j) := by
    funext j
    unfold SessionFind.ARM64.request needle
    rw [args.id]
    rfl
  have ep : endpointBytes s = field s.mem (OnWhoareyou.request i j+72) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  rw [id,ep,funext (put_slots args data)]
  exact ⟨data.sender,data.endpoint,data.slots⟩

theorem put_pair {base stop : BitVec 64} {i' : Input}
    (e : EntryPolicy base stop s) (d : EntryPolicy base stop t)
    (args : PutArgs i j s) (args' : PutArgs i' j t)
    (data : Cache i j s.mem) (data' : Cache i' j t.mem)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr)
    (pub : CachePublic i i') :
    ∃ (u v : State) (xs : List SessionPut.ARM64.Access),
      Completed base stop s u xs ∧ Completed base stop t v xs ∧
      xs.length ≤ 123269 := by
  obtain ⟨sender,endpoint,markers,ids,eps⟩ :=
    (put_scan args data).compare (put_scan args' data') pub
  have inputs : PublicInputs s t := by
    refine ⟨pc,sp,link,?_,?_,?_,?_,?_,?_,sender,endpoint,markers,ids,eps⟩
    · rw [args.work,args'.work,pub.work]
    · rw [args.id,args'.id,pub.slot j]
    · rw [args.ep,args'.ep,pub.slot j]
    · rw [args.write,args'.write,pub.work]
    · rw [args.read,args'.read,pub.work]
    · change table s = table t
      rw [put_table args data,put_table args' data',pub.state]
  have eq := _root_.ARM64.discv5_session_put.equal
  obtain ⟨u,xs,left,limit,_⟩ := eq.termination base stop s e
  obtain ⟨v,ys,right,_⟩ := eq.termination base stop t d
  have same := (eq.disclosure base stop s t u v xs ys
    e d inputs left right).1
  exact ⟨u,v,xs,left,same.symm ▸ right,limit⟩

end Discv5.OnWhoareyou.ARM64
