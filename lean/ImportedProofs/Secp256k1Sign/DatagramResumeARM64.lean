import ImportedProofs.Secp256k1Sign.DatagramAssembleARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.PacketDecode.ARM64 (stackBuffer)

variable {g : Decoder} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t : State}

theorem Decoded.resume {a : DecodeEntry g (decodeSite l base b sp) i s}
    {env tick xs} (run : Decoded a env tick xs t) (v : i.Valid)
    (data : Stored b i s.mem) (space : DecodeSpace b (stackBuffer s))
    (peer : ∀ p, retained b p → ∀ j cpu, (env.advance j cpu).mem.cells p = cpu.mem.cells p)
    (ctx : s.readReg64 (.gpr 28) = b.scratch)
    (access : t.readReg64 .x0 = 0#64 → MessageAccess (checkResult l t)) :
    let u := decideRoute l t
    Selected base sp b i t u ∧
      (reference i = none → u.pc = base+216 ∧ u.mem = t.mem) ∧
      ∀ d, reference i = some d →
        Delivered b i d (dispatchTo l d.destination u).mem := by
  have pass := run.selected ctx access
  exact ⟨pass,pass.dropped,fun _ yes => run.handed pass v (run.stored v data space peer) yes⟩

end Discv5.OnDatagram.ARM64
