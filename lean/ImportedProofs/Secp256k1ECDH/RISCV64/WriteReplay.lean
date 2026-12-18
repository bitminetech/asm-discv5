import ImportedProofs.Secp256k1ECDH.RISCV64.WriteGrants
import ImportedProofs.Secp256k1ECDH.RISCV64.UserStep

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Keccak256 (DecodedBytes CodeLoaded byteLength)
open Secp256k1PublicKey.RISCV64 (decodeChunk Op callerInstruction)
open LeanRV64D
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def tagDecode : DecodedBytes decodeChunk Op.width instructions 0 0x1da orTag :=
  ⟨instructions.take 147, instructions[147]!, instructions.drop 148, by decide +kernel,
    by decide +kernel, tag_decoded.1, by decide +kernel⟩

structure TagFetch (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base + 0x1da#64
  loaded : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base instructions
  even : s.pc.toNat % 2 = 0
  exec : s.mem.canExec s.pc 4 = true

theorem TagFetch.allowed {base : Addr} {s : CPU} (ok : TagFetch base s) :
    (orTag.accesses s).all (Access.permitted s.mem) = true := by
  simp [orTag, Op.accesses, Access.permitted, ok.even, ok.exec]

theorem TagFetch.native {base : Addr} {s : CPU} (ok : TagFetch base s)
    {layout : TranslatedMemory} {m : RegisterMachine}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance 4).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance 4).pc) s) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ callerInstruction (4, ast) = some orTag ∧
      VirtualState layout out (orTag.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out :=
  wrapper_user_step tagDecode ok.loaded ok.pc view profile nextProfile fetch data ok.even ok.exec ok.allowed

def publishEvents (s : CPU) :=
  observations beforeTag s ++ [orTag.accesses (tagSite s)] ++ observations afterTag (afterSite s)

structure WriteReplay (base : Addr) (s : CPU) : Prop where
  before : Replay (part (base + 0x1d4#64) beforeBytes) s (observations beforeTag s) (tagSite s)
  tag : TagFetch base (tagSite s)
  after : Replay (part (base + 0x1de#64) afterBytes) (afterSite s)
    (observations afterTag (afterSite s)) (published s)

theorem WriteReplay.progress {s t : CPU} (path : Progress s t) (run : WriteReplay s.pc t) :
    Progress s (published t) :=
  ((path.same (show (afterSite t).mem = t.mem from (tag_sites t).2.2.2.1)).advance run.after)

theorem write_count (s : CPU) : (publishEvents s).length = 73 := by
  rw [publishEvents, List.length_append, List.length_append,
    Secp256k1LiftX.RISCV64.observations_length, Secp256k1LiftX.RISCV64.observations_length]
  rw [List.length_singleton]
  decide +kernel

theorem ReadyToPublish.replay {s u t : CPU} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s) (path : Progress s t) : WriteReplay s.pc t := by
  obtain ⟨pre, post⟩ := ready.grants h path
  obtain ⟨site, atSite, afterPC, afterMem, _, _⟩ := tag_sites t
  have text := path.wrapper
  have first := text.slice 145 2 0x1d4 publish_code.2.1 (by decide)
  have middle := text.slice 147 1 0x1da tag_decoded.2.1 (by decide)
  have last := (path.same afterMem).wrapper.slice 148 70 0x1de tag_decoded.2.2.1 (by decide)
  have pc : (tagSite t).pc = s.pc + 0x1da#64 := by rw [site, ready.pc, BitVec.add_assoc]; rfl
  constructor
  · exact fragment_replay (before_checked s.pc) (s := t)
      (by rw [ready.pc]; exact (BitVec.add_zero _).symm) first.loaded first.executable pre
  · refine ⟨pc, ?_, ?_, ?_⟩
    · rw [atSite]
      exact text.loaded.bytes ()
    · rw [pc]
      exact middle.executable.align
    · rw [pc, atSite]
      have size : byteLength ((instructions.drop 147).take 1) = 4 := by decide +kernel
      rw [← size]
      exact middle.executable.executable
  · rw [publish_decomposition]
    exact fragment_replay (after_checked s.pc) (s := afterSite t)
      (by rw [afterPC, ready.pc, BitVec.add_assoc]; exact (BitVec.add_zero _).symm)
      last.loaded last.executable post

end Discv5.Imported.Secp256k1ECDH.RISCV64
