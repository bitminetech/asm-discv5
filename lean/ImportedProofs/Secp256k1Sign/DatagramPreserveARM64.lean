import ImportedProofs.Secp256k1Sign.DatagramRetain
import ImportedProofs.Secp256k1Sign.DatagramHandedARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.ARM64.Linked
open Crypto.Baseline (CallAccess BorrowScope)
open Discv5.MessageDecrypt.ARM64 (operation_keeps_other_cells)
open Discv5.PacketDecode.ARM64 (stackBuffer headerBuffer)

theorem decoder_frame {Image : Type} {code : Image → Program}
    {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)} {tick s xs t}
    (run : LinkedSchedule code env tick s xs t)
    (access : ∀ e ∈ xs, CallAccess scope (observedAccessEvent e))
    (p : Word) (off : ¬ scope.exclusive p)
    (stable : ∀ j cpu, (env.advance j cpu).mem.cells p = cpu.mem.cells p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick s out op routine rest allowed _ _ _ _ _ tail ih =>
    have outside := fun h => off ((access _ List.mem_cons_self).2.1 p h)
    exact (ih (fun e he => access e (List.mem_cons_of_mem _ he))).trans
      ((operation_keeps_other_cells allowed _ p outside).trans (stable tick s))

variable {g : Decoder} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t : State}

theorem Decoded.stored {a : DecodeEntry g (decodeSite l base b sp) i s}
    {env tick xs} (run : Decoded a env tick xs t) (v : i.Valid)
    (data : Stored b i s.mem) (space : DecodeSpace b (stackBuffer s))
    (peer : ∀ p, retained b p → ∀ j cpu, (env.advance j cpu).mem.cells p = cpu.mem.cells p) :
    Stored b i t.mem := by
  apply data.transfer v
  intro p hp
  have off : ¬ a.call.scope.exclusive p := by
    change ¬ ((headerBuffer s).Contains p ∨ (stackBuffer s).Contains p)
    rw [headerBuffer,a.header]
    exact space.outside p hp
  have eq : t.mem.cells p = s.mem.cells p := decoder_frame run.ran run.safe p off (peer p hp)
  simp only [Memory.read8,eq]

end Discv5.OnDatagram.ARM64
