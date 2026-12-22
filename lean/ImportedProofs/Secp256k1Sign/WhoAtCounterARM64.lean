import ImportedProofs.Secp256k1Sign.WhoTakenARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SendMessage (Within offset_within)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
  {x y : State} {xs : List Observation}
attribute [local irreducible] IDSign.reference DeriveKeys.reference publicKey ephemeral invokeSite

theorem Intact.sender (h : Intact s i u) (site : SenderCopy l s i j u)
    (entry : Entry u) (run : Completed u v xs) : Intact s i v := by
  have room := h.valid.room
  have dst : Within i.layout.outgoingId i.layout.scratch :=
    offset_within (off := 1240) (n := 32) h.valid.scratch.1 (by omega) (by decide)
  have moved := (site.leave entry run).2.2
  have queue := Copied.actions (dst := i.layout.outgoingId) (m := u.mem) (n := v.mem)
    moved h.valid dst (fun _ _ _ _ eq => eq)
  refine ⟨h.valid,h.free,h.queue.trans queue,?_⟩
  intro b hb
  apply Eq.trans _ (h.saved b hb)
  apply (_root_.ARM64.discv5_copy.equal.memorySafety u v xs entry run).2.1
  rintro ⟨n,hn,eq⟩
  rw [site.len] at hn
  rw [site.dst] at eq
  apply h.free b hb
  rw [eq]
  exact .inr (dst.2 _ (caller_region_contains_offset _ dst.1 n hn))


variable {sha copy : BitVec 64} {calls : Random.ARM64.BranchWords} {tr : List InstructionObservation}
    {w z : State}

structure SenderStart (sha copy : BitVec 64) (calls : Random.ARM64.BranchWords) (l : LinkLayout)
    (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (u v : State) (tr : List InstructionObservation) : Prop where
  draw : Taken l s i j .iv 312 sha copy calls u v tr
  data : ReadyIV i pt keys sig u.mem
  input : i.Valid
  entry : Entry (invokeSite l .copyId v)

structure AtCounter (l : LinkLayout) (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (sig : ByteArray) (v x : State) (xs : List Observation) : Prop where
  run : Completed (invokeSite l .copyId v) x xs
  next : Sending s i j x
  pc : x.pc = s.pc + 328
  call : CounterCall l s i j (invokeSite l .storeCounter x)
  data : ReadyCounter i pt keys sig (invokeSite l .storeCounter x).mem
  kept : Intact s i (invokeSite l .storeCounter x)

theorem SenderStart.call (a : SenderStart sha copy calls l s i j pt keys sig u v tr) :
    SenderCopy l s i j (invokeSite l .copyId v) :=
  (a.draw.start.call.to_sender a.draw.run).1

theorem SenderStart.advance (a : SenderStart sha copy calls l s i j pt keys sig u v tr)
    (run : Completed (invokeSite l .copyId v) x xs) : AtCounter l s i j pt keys sig v x xs := by
  have h := a.draw
  obtain ⟨next,ip,_⟩ := a.call.leave a.entry run
  obtain ⟨call,data⟩ := h.start.call.to_counter a.data h.kept.valid a.input h.start.sub h.run
    a.entry run
  have kept := h.kept.invoke (plain_copy_id l) h.pc
  have moved := kept.sender a.call a.entry run
  exact ⟨run,next,ip,call,data,moved.invoke (plain_store_counter l) ip⟩

theorem SenderStart.pair (a : SenderStart sha copy calls l s i j pt keys sig u v tr)
    (b : SenderStart sha copy calls l t k j qt keys' sig' w z tr)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) :
    ∃ x y xs, AtCounter l s i j pt keys sig v x xs ∧ AtCounter l t k j qt keys' sig' z y xs ∧
      xs.length ≤ 164 ∧ invokeEvents l .copyId v = invokeEvents l .copyId z ∧
      invokeEvents l .storeCounter x = invokeEvents l .storeCounter y := by
  obtain ⟨x,y,xs,left,right,_,_,bound⟩ := copy_pair a.entry b.entry (a.call.same b.call pc sp pub)
  rw [a.call.len] at bound
  have first := a.advance left
  have second := b.advance right
  exact ⟨x,y,xs,first,second,bound,
    (plain_copy_id l).events pc sp a.draw.pc b.draw.pc a.draw.active.stack b.draw.active.stack,
    (plain_store_counter l).events pc sp first.pc second.pc first.next.stack second.next.stack⟩

end Discv5.OnWhoareyou.ARM64
