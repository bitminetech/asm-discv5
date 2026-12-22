import ImportedProofs.Secp256k1Sign.DatagramAssembleX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.X86_64 (byteView)
open Discv5.PacketDecode.X86_64 (stackRegion)

variable {g : PacketDecode.X86_64.Program} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t : Cpu}

theorem Decoded.resume {a : DecodeEntry g (decodeSite l base b sp) i s}
    {env tick xs} (run : Decoded a env tick xs t) (v : i.Valid)
    (data : Stored b i (byteView s.mem)) (space : DecodeSpace b (stackRegion s))
    (peer : ∀ p, retained b p → ∀ j cpu, (env.memory j cpu).read p = cpu.mem.read p)
    (ctx : s.regs.r15 = b.scratch)
    (first : canonical (base+190) = true) (last : canonical (base+203) = true)
    (exit : canonical (base+208) = true)
    (hit : ∀ h : Handler, canonical (target l base h.edge) = true)
    (sep : Apart b.scratch 65536 (sp-8) 8) :
    let u := decideRoute l t
    Selected base sp b i t u ∧
      (reference i = none → u.rip = base+208 ∧ byteView u.mem = byteView t.mem) ∧
      ∀ d, reference i = some d →
        Delivered b i d (byteView (dispatchTo l d.destination u).mem) := by
  have pass := run.selected ctx first last exit
  exact ⟨pass,pass.dropped,fun _ yes => run.handed pass v (run.stored v data space peer) yes (hit _) sep⟩

end Discv5.OnDatagram.X86_64
