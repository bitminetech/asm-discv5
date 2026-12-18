import ImportedProofs.Discv5OnHandshake.X86_64PutCopy

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedX86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open SessionPut.X86_64 (find_input_registers private_stack_spill find_stack_private wholeStack find_input_word)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionFind.X86_64 (Authority table slotAddress)
variable {text : Word → Prop} {ret : Word} {auth : Authority}

theorem put_stage (v : l.Valid d) (arch : l.isa = .x86_64)
    (call : AtChild base l q .put s) (args : PutArgs l s) (data : Cache l i (byteView s.mem))
    (st : PutStack l s) (slot : SlotWindows l (selectedAddress s))
    (host : PutHost l ret s auth text) :
    StagePolicy auth (putGrants auth) (putGrants auth) ret s := by
  have area := put_areas v
  have sc (a) (h : l.scratch.Contains a) := st.away a (fun bad => v.stackScratch a ⟨bad,h⟩)
  have parent (j hj) := (host.separate _ (host.own_at j hj)).1
  have copy (j hj) := (host.separate _ (host.copy_at j hj)).1
  have first := first_setup s
  have second := second_setup s
  have src1 : Within ⟨s.regs.rsi,32⟩ l.scratch := by rw [args.id]; exact area.id
  have src2 : Within ⟨s.regs.rdx,32⟩ l.scratch := by rw [args.ep]; exact area.endpoint
  have dst1 : Copy.X86_64.destination (firstInput s) = firstSlot s := by
    rw [Copy.X86_64.destination,first.dstAt,first.count]; rfl
  have dst2 : Copy.X86_64.destination (secondInput s) = secondSlot s := by
    rw [Copy.X86_64.destination,second.dstAt,second.count]; rfl
  refine ⟨call.live,host.images.1,?_,host.loop,host.findCanonical,
    put_find v arch call args data host.find (fun a h => (host.separate a h).1),host.findStop,
    fun j hj => st.away _ (parent j hj),?_,?_,?_,?_,?_,?_,host.copyCanonical,
    put_copy v host st call.live call.forward first (by decide) src1 slot.first,
    put_copy v host st call.live call.forward second (by decide) src2 slot.second,
    ?_,?_,?_,fun j hj => st.no_link (parent j hj),?_,
    fun j hj bad => copy j hj (st.nested _ bad),fun j hj => st.no_link (copy j hj)⟩
  · exact fun k hk j hj b hb => st.spill _ (parent b hb) k (by omega) j hj
  · rw [SessionFind.X86_64.context,args.work]
    exact fun j hj => sc _ (put_inside area.context j hj)
  · rw [SessionFind.X86_64.needle,args.id]
    exact fun j hj => (sc _ (put_inside area.id j hj)).1
  · rw [SessionFind.X86_64.endpoint,args.ep]
    exact fun j hj => (sc _ (put_inside area.endpoint j hj)).1
  · intro j hj b hb
    rw [slotAddress,put_table args data,SendMessage.slot_address]
    have hit := put_inside ((Layout.slot_inside v hj).trans area.table) b (by change b < 112; omega)
    exact st.away _ (fun bad => v.stackState _ ⟨bad,hit⟩)
  · rw [put_table args data]
    exact Nat.pos_of_ne_zero fun h => SendMessage.slot_nonzero (j := 0) v (by decide)
      (BitVec.eq_of_toNat_eq h)
  · rw [put_table args data]
    exact area.table.1
  · change ¬(Copy.X86_64.code (firstInput s)).Contains ret
    rw [Copy.X86_64.code,first.pc]
    exact host.copyOutside
  · intro j hj
    change ¬(Copy.X86_64.destination (firstInput s)).Contains _
    rw [dst1]
    exact fun h => (host.separate _ (host.own_at j hj)).2 (slot.first.2 _ h)
  · intro j hj
    change ¬(Copy.X86_64.destination (secondInput s)).Contains _
    rw [dst2]
    exact fun h => (host.separate _ (host.own_at j hj)).2 (slot.second.2 _ h)
  · intro j hj
    change ¬(Copy.X86_64.destination (firstInput s)).Contains _
    rw [dst1]
    exact fun h => (host.separate _ (host.copy_at j hj)).2 (slot.first.2 _ h)

end Discv5.OnHandshake.X86_64
