import ImportedProofs.Secp256k1Sign.WhoPutRISCV64
import ImportedProofs.Secp256k1Sign.WhoCachePublic

namespace Discv5.OnWhoareyou.RISCV64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.RISCV64 (table slotData slotAddress context request endpointBytes needle endpoint scratch statePointer)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement view)
open PacketEncode.RISCV64 (ramView view_word)
open SessionPut.RISCV64 (readKey writeKey clockValue clock)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {j : Nat}
  {i : Input} {k : SessionKeys} {s t : Machine} {p : Placement}

open SessionPut.RISCV64 (Entry PublicEq Completed)

theorem put_scan (args : PutArgs i j s) (data : Cache i j (ramView p s)) :
    ScanPublic (SessionFind.RISCV64.request p s) (endpointBytes p s) (slotData p s) i := by
  have id : SessionFind.RISCV64.request p s = field (ramView p s) (OnWhoareyou.request i j) := by
    funext j
    unfold SessionFind.RISCV64.request needle
    rw [args.id]
    rfl
  have ep : endpointBytes p s = field (ramView p s) (OnWhoareyou.request i j+72) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  rw [id,ep,funext (put_slots args data)]
  exact ⟨data.sender,data.endpoint,data.slots⟩

theorem put_pair {base : BitVec 64} {q : Placement} {i' : Input}
    (e : Entry p s base) (d : Entry q t base)
    (args : PutArgs i j s) (args' : PutArgs i' j t)
    (data : Cache i j (ramView p s)) (data' : Cache i' j (ramView q t))
    (sp : SessionPut.RISCV64.stackPointer s = SessionPut.RISCV64.stackPointer t)
    (link : LogDistance.RISCV64.link s = LogDistance.RISCV64.link t)
    (pub : CachePublic i i') :
    ∃ (u v : Machine) (xs : List SessionPut.RISCV64.Access),
      Completed base s u xs ∧ Completed base t v xs ∧
      xs.length ≤ 155945 := by
  obtain ⟨sender,endpoint,markers,ids,eps⟩ :=
    (put_scan args data).compare (put_scan args' data') pub
  have inputs : PublicEq p q s t := by
    refine ⟨sp,link,?_,?_,?_,?_,?_,?_,sender,endpoint,markers,ids,eps⟩
    · simp only [SessionPut.RISCV64.scratch,scratch,args.work,args'.work,pub.work]
    · simp only [SessionPut.RISCV64.needle,needle,args.id,args'.id,pub.slot j]
    · simp only [SessionPut.RISCV64.endpoint,SessionFind.RISCV64.endpoint,args.ep,args'.ep,pub.slot j]
    · simp only [SessionPut.RISCV64.writeKey,args.write,args'.write,pub.work]
    · simp only [SessionPut.RISCV64.readKey,args.read,args'.read,pub.work]
    · change table p s = table q t
      rw [put_table args data,put_table args' data',pub.state]
  have eq := _root_.RISCV64.discv5_session_put.equal
  obtain ⟨u,xs,left,limit,_⟩ := eq.termination p s base e
  obtain ⟨v,ys,right,_⟩ := eq.termination q t base d
  have same := (eq.publicTrace p q s t u v base xs ys
    e d inputs left right).1
  exact ⟨u,v,xs,left,same.symm ▸ right,limit⟩

end Discv5.OnWhoareyou.RISCV64
