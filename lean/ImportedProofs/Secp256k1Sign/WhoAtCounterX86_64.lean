import ImportedProofs.Secp256k1Sign.WhoTakenX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SendMessage (Within offset_within)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (savedBase)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
  {x y : Cpu} {xs : List Observation} {g f : Grants}
attribute [local irreducible] IDSign.reference DeriveKeys.reference publicKey ephemeral invokeSite

theorem Intact.sender (h : Intact s i u) (site : SenderCopy l s i j u)
    (entry : Entry g u) (run : Completed u v xs) : Intact s i v := by
  have room := h.valid.room
  have dst : Within i.layout.outgoingId i.layout.scratch :=
    offset_within (off := 1240) (n := 32) h.valid.scratch.1 (by omega) (by decide)
  have moved := (site.leave entry run).2.2
  have queue := Copied.actions (dst := i.layout.outgoingId) (m := (byteView u.mem)) (n := (byteView v.mem))
    moved h.valid dst (fun _ _ _ _ eq => eq)
  refine ⟨h.valid,h.free,h.actions,h.queue.trans queue,?_⟩
  intro b hb
  apply Eq.trans _ (h.saved b hb)
  apply moved.frame
  intro n hn eq
  change savedBase s + BitVec.ofNat 64 b = i.layout.outgoingId.base + BitVec.ofNat 64 n at eq
  apply h.free b hb
  rw [eq]
  exact .inr (dst.2 _ (caller_region_contains_offset _ dst.1 n hn))


variable {sha : Val} {d : UInt32} {auth owner : Crypto.Baseline.Authority} {tr : List Crypto.X86_64.Event}
    {w z : Cpu}

structure SenderStart (sha : Val) (d : UInt32) (auth : Crypto.Baseline.Authority) (g : Grants) (l : LinkLayout)
    (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (u v : Cpu) (tr : List Crypto.X86_64.Event) : Prop where
  draw : Taken l s i j .iv 319 sha d auth u v tr
  data : ReadyIV i pt keys sig (byteView u.mem)
  input : i.Valid
  sender : canonical (target l s.rip .copyId) = true
  counter : canonical (target l s.rip .storeCounter) = true
  clear : PushClear s i
  entry : Entry g (invokeSite l .copyId v)

structure AtCounter (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (sig : ByteArray) (v x : Cpu) (xs : List Observation) : Prop where
  run : Completed (invokeSite l .copyId v) x xs
  next : Sending s i j x
  pc : x.rip = s.rip + 338
  call : CounterCall l s i j (invokeSite l .storeCounter x)
  data : ReadyCounter i pt keys sig (byteView (invokeSite l .storeCounter x).mem)
  kept : Intact s i (invokeSite l .storeCounter x)

theorem SenderStart.call (a : SenderStart sha d auth g l s i j pt keys sig u v tr) :
    SenderCopy l s i j (invokeSite l .copyId v) :=
  (a.draw.start.call.to_sender a.draw.run a.sender a.clear).1

theorem SenderStart.advance (a : SenderStart sha d auth g l s i j pt keys sig u v tr)
    (run : Completed (invokeSite l .copyId v) x xs) : AtCounter l s i j pt keys sig v x xs := by
  have h := a.draw
  obtain ⟨next,ip,_⟩ := a.call.leave a.entry run
  obtain ⟨call,data⟩ := h.start.call.to_counter a.data h.kept.valid a.input h.start.sub h.run
    a.sender a.counter a.clear a.entry run
  have kept := h.kept.invoke (plain_copy_id l) h.pc h.active.stack h.active.live a.sender
  have moved := kept.sender a.call a.entry run
  exact ⟨run,next,ip,call,data,moved.invoke (plain_store_counter l) ip next.stack next.live a.counter⟩

theorem SenderStart.pair (a : SenderStart sha d auth g l s i j pt keys sig u v tr)
    (b : SenderStart sha d owner f l t k j qt keys' sig' w z tr)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) :
    ∃ x y xs, AtCounter l s i j pt keys sig v x xs ∧ AtCounter l t k j qt keys' sig' z y xs ∧
      xs.length = 36 ∧ invokeEvents l .copyId v = invokeEvents l .copyId z ∧
      invokeEvents l .storeCounter x = invokeEvents l .storeCounter y := by
  obtain ⟨x,y,xs,left,right,_,_,bound⟩ := copy_pair a.entry b.entry (a.call.same b.call pc sp pub)
  rw [a.call.len] at bound
  have first := a.advance left
  have second := b.advance right
  exact ⟨x,y,xs,first,second,bound,
    (plain_copy_id l).events pc sp a.draw.pc b.draw.pc a.draw.active.stack b.draw.active.stack a.draw.active.live b.draw.active.live,
    (plain_store_counter l).events pc sp first.pc second.pc first.next.stack second.next.stack first.next.live second.next.live⟩

end Discv5.OnWhoareyou.X86_64
