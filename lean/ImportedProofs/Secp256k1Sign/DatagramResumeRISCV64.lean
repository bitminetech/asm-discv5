import ImportedProofs.Secp256k1Sign.DatagramAssembleRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open LeanRV64D
open Discv5.PacketDecode.RISCV64 (stackBuffer scope ticks)

variable {g : Decoder} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t : CPU} {m n : RegisterMachine} {before after : Arm64.Memory}

theorem Decoded.resume {a : DecodeEntry g (decodeSite l base b sp) i s m}
    {plan ops xs} (run : Decoded a plan ops xs n t) (v : i.Valid)
    (data : Stored b i before) (space : DecodeSpace b (stackBuffer s))
    (mapping : ∀ p, retained b p → Viewed g m before p ∧ Viewed g n after p)
    (unique : ∀ p, retained b p → ∀ q, (scope g.image s i.inbound.size).exclusive q →
      g.layout.backing q = g.layout.backing p → q = p)
    (peer : ∀ p, retained b p → ∀ w, some w ∈ ticks plan 0 ops.length →
      w.physical ≠ g.layout.backing p)
    (header : ∀ j < 1064, Viewed g n after (b.scratch+136+BitVec.ofNat 64 j))
    (ctx : s.reg 26 = b.scratch) :
    let caller := { t with mem := after }
    let u := decideRoute caller
    Selected base sp b i caller u ∧
      (reference i = none → u.pc = base+192 ∧ u.mem = after) ∧
      ∀ d, reference i = some d →
        Delivered b i d (dispatchTo l base d.destination u).mem := by
  let caller := { t with mem := after }
  obtain ⟨ip,top,kept,res,_⟩ := run.returned
  have tag : Flag (decodeSite l base b (caller.reg 2)) i caller.mem :=
    fun _ yes => (run.view_header header yes).flag
  obtain ⟨pc,mem,sp',root,arg⟩ := branch_effect l base caller ip (kept.trans ctx) res tag
  have pass : Selected base sp b i caller (decideRoute caller) :=
    ⟨pc,mem,sp'.trans top,root,arg⟩
  refine ⟨pass,pass.dropped,?_⟩
  intro d yes
  obtain ⟨_,_,_,_,_,out⟩ := pass.called yes l
  rw [out]
  exact delivered yes v (run.stored v data space mapping unique peer) (run.view_header header yes)

end Discv5.OnDatagram.RISCV64
