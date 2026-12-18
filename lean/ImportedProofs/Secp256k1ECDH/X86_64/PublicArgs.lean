import ImportedProofs.Secp256k1ECDH.X86_64.PublicChild

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Poly1305.X86_64 (save_word_effect save_word_accesses)
open Secp256k1PointAffine.X86_64 (leaq)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem stores_public {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (l : s.ms = none) (r : t.ms = none) :
    publicEvents keyStores s = publicEvents keyStores t := by
  simp only [keyStores, publicEvents, save_word_accesses, save_word_effect, l, r]
  simp only [pc, stack]

private theorem args_public {s t : Cpu} (pc : s.rip = t.rip)
    (l : s.ms = none) (r : t.ms = none) :
    publicEvents mulArguments s = publicEvents mulArguments t := by
  simp only [mulArguments, publicEvents, leaq]
  rw [step_lea _ _ _ l rfl, step_lea _ _ _ (by exact l) rfl,
    step_lea _ _ _ r rfl, step_lea _ _ _ (by exact r) rfl]
  change [(s.rip, _, []), (s.rip + 5#64, _, []), (s.rip + 5#64 + 8#64, _, [])] =
    [(t.rip, _, []), (t.rip + 5#64, _, []), (t.rip + 5#64 + 8#64, _, [])]
  rw [pc]

theorem setup_public {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (l : s.ms = none) (r : t.ms = none) :
    mulEvents s = mulEvents t := by
  have liveS : (captured s).ms = none := by rw [captured, store_key s l]; exact l
  have liveT : (captured t).ms = none := by rw [captured, store_key t r]; exact r
  have addr : (captured s).rip = (captured t).rip := by rw [captured, captured, store_key s l, store_key t r]; simp [pc]
  have sp : (captured s).regs.get .rsp = (captured t).regs.get .rsp := by
    rw [captured, captured, store_key s l, store_key t r]; exact stack
  have a := (mul_arguments _ liveS).1
  have b := (mul_arguments _ liveT).1
  rw [mulEvents, mulEvents, stores_public pc stack l r, args_public addr liveS liveT,
    mulSite, mulSite, a.pc, b.pc, a.stack, b.stack, addr, sp]

private theorem affine_args_public {s t : Cpu} (pc : s.rip = t.rip)
    (hs : s.ms = none) (ht : t.ms = none) :
    publicEvents affineArguments s = publicEvents affineArguments t := by
  simp only [affineArguments, publicEvents, leaq]
  rw [step_lea _ _ _ hs rfl, step_lea _ _ _ ht rfl]
  change [(s.rip, _, []), (s.rip + 8#64, _, [])] = [(t.rip, _, []), (t.rip + 8#64, _, [])]
  rw [pc]

theorem affine_setup_public {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (l : s.ms = none) (r : t.ms = none) :
    affineEvents s = affineEvents t := by
  have a := affine_arguments s l
  have b := affine_arguments t r
  rw [affineEvents, affineEvents, affine_args_public pc l r, affineSite, affineSite,
    a.pc, b.pc, a.stack, b.stack, pc, stack]

end Discv5.Imported.Secp256k1ECDH.X86_64
