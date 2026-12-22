import ImportedProofs.Secp256k1Sign.WhoProjectRISCV64
import ImportedProofs.Secp256k1Sign.WhoFlow

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.SendMessage.RISCV64 (PrefixEffect)
open Discv5.MsgFinish.RISCV64 (layout)
open Discv5.PacketEncode.RISCV64 (ramView translation seqPlacement)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.RecordChange.RISCV64 (projection Projected copy_projection)

set_option maxRecDepth 42000
set_option maxHeartbeats 3300000

variable {s t u v : CPU} {i : Input} {j : Nat} {l : LinkLayout} {p : Placement}
  {m n r z : RegisterMachine} {pt : Vector UInt8 33}
  {keys : EthLibIdentity.Networking.Discv5.SessionKeys} {sig : ByteArray}
  {a : DrawSpace} {link : Hash.RISCV64.LinkedImage}

def sampleEntry (l : LinkLayout) (s v : CPU) (d : Sample) :=
  entryState l d.edge s.pc (prepareDraw v d)

def senderEntry (l : LinkLayout) (s v : CPU) :=
  entryState l .copyId s.pc (copyIdArgs.foldl (fun q op => op.step q) v)

theorem HeaderActive.start_iv {pre : Memory}
    (h : HeaderActive s i j v) (ip : v.pc = s.pc + 272) (selected : v.reg 10 = (chosenSlot i).base)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (offer : Offer i j pt keys sig pre) (run : Stored i keys pre v.mem)
    (g : DrawGrant p a link i (sampleEntry l s v .iv) m) :
    SampleCall l s i j .iv 296 (sampleEntry l s v .iv) ∧ ReadyIV i pt keys sig (ramView p m) := by
  obtain ⟨_,call,keep⟩ := h.iv ip selected l
  refine ⟨call,offer.begin_iv valid input run ?_⟩
  intro q hit
  exact (g.entry.entry.view.ram q (g.visible q hit)).trans
    (congrArg (fun mem : Memory => mem.read8 q) keep)

theorem SampleCall.to_sender {xs} (h : SampleCall l s i j .iv 296 u)
    (g : DrawGrant p a link i u m) (run : SampleRun .iv p a link i u m n xs) :
    ∃ x, Random.RISCV64.WrapperEffect link u x ∧
      VirtualState (translation p a.seen a.owned) n x ∧
      SenderCopy l s i j (senderEntry l s x) ∧
      ∀ q, held i q → (senderEntry l s x).mem.read8 q = (ramView p n).read8 q := by
  obtain ⟨x,effect,view⟩ := run.1.out
  obtain ⟨active,ip⟩ := h.after g.entry.entry.view.regs view.regs run.2.2.2.2.1
  obtain ⟨_,call,mem⟩ := active.copy_id ip l
  refine ⟨x,effect,view,call,?_⟩
  intro q hit
  exact (congrArg (fun mem : Memory => mem.read8 q) mem).trans (view.ram q (g.visible q hit)).symm

def counterEntry (l : LinkLayout) (s v : CPU) :=
  entryState l .storeCounter s.pc (storeCounterArgs.foldl (fun q op => op.step q) v)

theorem SenderCopy.to_counter {tr xs} {b : PartySpace} (h : SenderCopy l s i j v)
    (start : ReadyIV i pt keys sig (ramView p m)) (valid : i.layout.Valid i.send) (input : i.Valid)
    (g : DrawGrant p a link i u m) (run : SampleRun .iv p a link i u m n xs)
    (prior : ∀ q, held i q → v.mem.read8 q = (ramView p n).read8 q)
    (view : VirtualState (translation p b.seen b.owned) r v)
    (visible : ∀ q, held i q → b.seen q)
    (unique : ∀ x, held i x → ∀ y, i.layout.outgoingId.Contains y → p.physical x = p.physical y → x = y)
    (entry : Copy.RISCV64.Entry (layout p) (target l s.pc .copyId) r)
    (moved : Copy.RISCV64.Call (target l s.pc .copyId) r z tr) :
    let x := afterID p b v z
    Projected (translation p b.seen b.owned) p.ordinary r z v ∧
    CounterCall l s i j (counterEntry l s x) ∧ ReadyCounter i pt keys sig (counterEntry l s x).mem := by
  have frame := copy_projection entry moved view
  obtain ⟨active,ip,data⟩ := h.leave view.regs frame.mapped.regs entry moved
  obtain ⟨_,call,mem⟩ := active.store_counter ip l
  exact ⟨frame,call,start.sender valid input g.stack run.2.2.1 data unique
    (fun q hit => (view.ram q (visible q hit)).trans (prior q hit))
    (fun q hit => (congrArg (fun t : Memory => t.read8 q) mem).trans
      (frame.mapped.ram q (visible q hit)).symm)⟩

theorem CounterCall.to_suffix {tr} {seen owned : Addr → Prop} (h : CounterCall l s i j u)
    (start : ReadyCounter i pt keys sig u.mem) (valid : i.layout.Valid i.send)
    (view : VirtualState (translation p seen owned) m u)
    (visible : ∀ q, held i q → seen q)
    (unique : ∀ q, held i q → ∀ b, i.layout.scratch.Contains b → p.physical q = p.physical b → q = b)
    (run : PrefixEffect (seqPlacement p) (target l s.pc .storeCounter) m n tr)
    (data : CounterBytes i (ramView p n)) :
    let x := projection (translation p seen owned) n u
    Projected (translation p seen owned) p.ordinary m n u ∧
    SampleCall l s i j .suffix 336 (sampleEntry l s x .suffix) ∧
    ReadySuffix i pt keys sig (sampleEntry l s x .suffix).mem := by
  have frame := counter_projection view run
  obtain ⟨active,ip,writes⟩ := h.leave valid view.regs frame.mapped.regs unique run
  obtain ⟨_,call,mem⟩ := active.suffix ip l
  refine ⟨frame,call,start.store valid data ?_ ?_⟩
  · exact fun q hit away => (writes q hit away).trans (view.ram q (visible q hit))
  · exact fun q hit => (congrArg (fun t : Memory => t.read8 q) mem).trans
      (frame.mapped.ram q (visible q hit)).symm

theorem suffix_ready (h : ReadySuffix i pt keys sig u.mem) (valid : i.layout.Valid i.send)
    (g : DrawGrant p a link i u m) : ReadySuffix i pt keys sig (ramView p m) := by
  have ready : ReadyCounter i pt keys sig u.mem := ⟨h.state,h.header⟩
  exact ready.store valid h.counter (SendMessage.Changes.refl _ _ _)
    (fun q hit => g.entry.entry.view.ram q (g.visible q hit))

theorem SampleCall.to_attach {xs} (h : SampleCall l s i j .suffix 336 u)
    (start : ReadySuffix i pt keys sig (ramView p m)) (valid : i.layout.Valid i.send)
    (g : DrawGrant p a link i u m) (run : SampleRun .suffix p a link i u m n xs) :
    ∃ x, Random.RISCV64.WrapperEffect link u x ∧
      VirtualState (translation p a.seen a.owned) n x ∧
      Sending s i j x ∧ x.pc = s.pc + 336 ∧ ReadyAttach i pt keys sig x.mem := by
  obtain ⟨x,effect,view⟩ := run.1.out
  obtain ⟨active,ip⟩ := h.after g.entry.entry.view.regs view.regs run.2.2.2.2.1
  exact ⟨x,effect,view,active,ip,(start.finish valid g.stack run.2.2.1).keep valid
    (fun q hit => (view.ram q (g.visible q hit)).symm)⟩

end Discv5.OnWhoareyou.RISCV64
