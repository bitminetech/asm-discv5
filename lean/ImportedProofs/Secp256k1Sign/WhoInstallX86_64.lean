import ImportedProofs.Secp256k1Sign.WhoPutX86_64
import ImportedProofs.Secp256k1Sign.WhoCachePublic

namespace Discv5.OnWhoareyou.X86_64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.X86_64 (table slotData slotAddress context request endpointBytes needle endpoint)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open DeriveKeys.X86_64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {j : Nat}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionPut.ExpectedX86_64 (EntryPolicy PublicInputs Completed)

theorem put_scan (args : PutArgs i j s) (data : Cache i j (byteView s.mem)) :
    ScanPublic (SessionFind.X86_64.request s) (endpointBytes s) (slotData s) i := by
  have id : SessionFind.X86_64.request s = field (byteView s.mem) (OnWhoareyou.request i j) := by
    funext j
    unfold SessionFind.X86_64.request needle
    rw [args.id]
    rfl
  have ep : endpointBytes s = field (byteView s.mem) (OnWhoareyou.request i j+72) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  rw [id,ep,funext (put_slots args data)]
  exact ⟨data.sender,data.endpoint,data.slots⟩

theorem put_pair {stop : BitVec 64} {a b : SessionFind.X86_64.Authority}
    {g h g' h' : Copy.X86_64.Grants} {i' : Input}
    (e : EntryPolicy a g h stop s) (d : EntryPolicy b g' h' stop t)
    (args : PutArgs i j s) (args' : PutArgs i' j t)
    (data : Cache i j (byteView s.mem)) (data' : Cache i' j (byteView t.mem))
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (link : SessionFind.X86_64.continuation s = SessionFind.X86_64.continuation t)
    (pub : CachePublic i i') :
    ∃ (u v : Cpu) (xs : List SessionPut.X86_64.Access),
      Completed stop s u xs ∧ Completed stop t v xs ∧
      xs.length ≤ 157585 := by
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
  have eq := _root_.X86_64.discv5_session_put.equal
  obtain ⟨u,xs,left,limit,_⟩ := eq.termination a g h stop s e
  obtain ⟨v,ys,right,_⟩ := eq.termination b g' h' stop t d
  have same := (eq.disclosure a b g h g' h' stop stop s t u v xs ys
    e d inputs left right).1
  exact ⟨u,v,xs,left,same.symm ▸ right,limit⟩

end Discv5.OnWhoareyou.X86_64
