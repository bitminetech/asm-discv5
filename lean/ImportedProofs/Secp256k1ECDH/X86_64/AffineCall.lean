import ImportedProofs.Secp256k1ECDH.X86_64.Product

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def affineSite (s : Cpu) := execute affineArguments s
def affineEntry (s : Cpu) := step affineBranch (affineSite s)
def affineEvents (s : Cpu) : List Event :=
  publicEvents affineArguments s ++
    [((affineSite s).rip, affineBranch, [⟨true, (affineSite s).regs.get .rsp - 8#64, 8⟩])]

structure AffineCall (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = affineBase base
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  dest : t.regs.get .r12 = s.regs.get .r12
  source : t.regs.get .rsi = s.regs.get .rsp + 96#64
  output : t.regs.get .rdi = s.regs.get .rsp + 224#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0xd2#64)
  live : t.ms = none

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem affine_replay {s u t : Cpu} {a : Authority} {p} {events}
    (h : Entry s a) (result : Product s u t p) (path : LinkedReplay (familyAt s.rip) a s events t) :
    LinkedReplay (familyAt s.rip) a t (affineEvents t) (affineEntry t) ∧
      (affineEvents t).length = 3 ∧ AffineCall s.rip t (affineEntry t) := by
  have argsData : DataGrants a affineArguments t :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have args := affine_arguments t result.live
  have siteLive := args.live.trans result.live
  have code := h.executable .wrapper
  have loaded := path.keeps_code code (h.code .wrapper)
  have prepared := (wrapper_fragment_traced preparations_checked.2.2.1 result.pc
    loaded code argsData siteLive).1
  have target : (affineSite t).rip = s.rip + BitVec.ofNat 64 affineCall := by
    rw [affineSite, args.pc, result.pc, BitVec.add_assoc]; rfl
  have sp : (affineSite t).regs.get .rsp = t.regs.get .rsp := args.stack
  have jump := call_replay target (prepared.keeps_code code loaded) code siteLive
    (by decide) (by decide) call_decoding.2.2 (by
      rw [sp, result.sp, BitVec.sub_sub]
      exact h.child_slot)
  refine ⟨prepared.append jump, rfl, ?_⟩
  rw [affineEntry, affine_branch _ _ target siteLive (h.near affineOffset (by decide))]
  constructor <;> simp (config := {decide := true}) [affineSite, args.stack, args.memory,
    args.output, args.input, args.dst, siteLive, Regs.get_set_ne]

end Discv5.Imported.Secp256k1ECDH.X86_64
