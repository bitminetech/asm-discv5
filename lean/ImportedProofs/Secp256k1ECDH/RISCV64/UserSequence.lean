import ImportedProofs.Secp256k1ECDH.RISCV64.UserStep
import ImportedProofs.Secp256k1ECDH.RISCV64.Publish

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Secp256k1PublicKey.RISCV64 (Op decodeChunk callerInstruction)
open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure WrapperSite (layout : TranslatedMemory) (base : Addr) (s : CPU)
    (m : RegisterMachine) (op : Op) : Prop where
  located : ∃ off, Nonempty (DecodedBytes decodeChunk Op.width instructions 0 off op) ∧
    s.pc = base + BitVec.ofNat 64 off
  loaded : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base instructions
  profile : UserDecodeProfile m
  nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc)
  fetch : FetchAuthority layout m s
  data : VirtualData layout (setNextPC m (s.advance op.width).pc) s
  even : s.pc.toNat % 2 = 0
  executable : s.mem.canExec s.pc 4 = true
  allowed : (op.accesses s).all (Access.permitted s.mem) = true

inductive WrapperUserExecution (layout : TranslatedMemory) :
    RegisterMachine → CPU → List Op → RegisterMachine → CPU → Prop
  | nil {m s} (view : VirtualState layout m s) : WrapperUserExecution layout m s [] m s
  | cons {m s op ops mid out t ast}
      (retired : stepScalar.run m = .ok (some ast) mid)
      (decoded : callerInstruction (op.width, ast) = some op)
      (system : SystemRegistersAgree m mid) (frame : RAMFrame layout.owned m mid)
      (effects : NativeEffects m mid)
      (rest : WrapperUserExecution layout mid (op.step s) ops out t) :
      WrapperUserExecution layout m s (op :: ops) out t

def WrapperReady (layout : TranslatedMemory) (base : Addr) : CPU → List Op → Prop
  | _, [] => True
  | s, op :: ops =>
    (∀ m, VirtualState layout m s → WrapperSite layout base s m op) ∧
    WrapperReady layout base (op.step s) ops

theorem wrapper_user_execution {layout : TranslatedMemory} {base : Addr}
    {s : CPU} {m : RegisterMachine} {ops : List Op}
    (view : VirtualState layout m s) (ready : WrapperReady layout base s ops) :
    ∃ out, WrapperUserExecution layout m s ops out (executeWrapper ops s) := by
  induction ops generalizing s m with
  | nil => exact ⟨m, .nil view⟩
  | cons op ops ih =>
    have h := ready.1 m view
    obtain ⟨off, ⟨site⟩, pc⟩ := h.located
    obtain ⟨ast, step, retire, decoded, next, system, frame, effects⟩ :=
      wrapper_user_step site h.loaded pc view h.profile h.nextProfile h.fetch h.data h.even h.executable h.allowed
    obtain ⟨out, rest⟩ := ih next ready.2
    exact ⟨out, .cons retire decoded system frame effects rest⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
