import ImportedProofs.Secp256k1Sign.WhoAtCounterX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


open Discv5.StoreBE.X86_64
open SendMessage.Layout (atOffset)


open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {x y : Cpu}

structure CounterStart (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (sig : ByteArray) (u : Cpu) : Prop where
  call : CounterCall l s i j u
  data : ReadyCounter i pt keys sig (byteView u.mem)
  kept : Intact s i u
  entry : Entry (target l s.rip .storeCounter) u
  ok : canonical (target l s.rip .drawTail) = true
  clear : PushClear s i

structure TailEntry (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (sig : ByteArray) (v : Cpu) : Prop where
  active : Sending s i j v
  pc : v.rip = s.rip + 358
  call : SampleCall l s i j .suffix 376 (invokeSite l .drawTail v)
  data : ReadySuffix i pt keys sig (byteView (invokeSite l .drawTail v).mem)
  kept : Intact s i (invokeSite l .drawTail v)

theorem CounterStart.leave {tr} (h : CounterStart l s i j pt keys sig u)
    (run : PrefixEffect (target l s.rip .storeCounter) u v tr) (data : CounterBytes i (byteView v.mem)) :
    TailEntry l s i j pt keys sig v := by
  have valid := h.kept.valid
  obtain ⟨active,ip,_⟩ := h.call.leave run
  obtain ⟨call,ready⟩ := h.call.to_suffix h.data valid run h.ok h.clear data
  have kept : Intact s i v := by
    apply h.kept.local_write
    intro q off
    apply run.frame
    change ¬ (Discv5.Baseline.Region.mk (u.regs.rdi) ((output u).size)).Contains q
    rw [h.call.dst,run.width]
    have room := valid.room
    have nonce := SendMessage.offset_within (off := 1216) (n := 4) valid.scratch.1 (by omega) (by decide)
    exact fun hit => off (.inr (nonce.2 q hit))
  exact ⟨active,ip,call,ready,kept.invoke (plain_draw_tail l) ip active.stack active.live h.ok⟩

theorem CounterStart.pair (a : CounterStart l s i j pt keys sig u)
    (b : CounterStart l t k j qt keys' sig' v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) :
    ∃ x y tr, PrefixEffect (target l s.rip .storeCounter) u x tr ∧
      PrefixEffect (target l t.rip .storeCounter) v y tr ∧
      TailEntry l s i j pt keys sig x ∧ TailEntry l t k j qt keys' sig' y ∧
      invokeEvents l .drawTail x = invokeEvents l .drawTail y := by
  obtain ⟨x,y,tr,one,two,data,other⟩ := a.call.pair b.call pub pc sp a.entry b.entry
  have left := a.leave one data
  have right := b.leave two other
  exact ⟨x,y,tr,one,two,left,right,
    (plain_draw_tail l).events pc sp left.pc right.pc left.active.stack right.active.stack left.active.live right.active.live⟩

end Discv5.OnWhoareyou.X86_64
