import ImportedProofs.Secp256k1Decompress.X86_64.Dispatch

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1PointAffine.X86_64 (leaq)
open Secp256k1LiftX.X86_64 (decodeChunk)

def prepareAffine : List Instr := [leaq .rdi .rsp 96#64 5, move .rsi .rsp]
def affineBranch : Instr := ⟨.call (.rel 0x1ca8#64), 5⟩
def affineState (s : Cpu) : Cpu := step affineBranch (execute prepareAffine s)

def affineCallEvents (s : Cpu) : List Event :=
  parentTrace prepareAffine s ++ [((execute prepareAffine s).rip, affineBranch,
    [⟨true, (execute prepareAffine s).regs.get .rsp - 8#64, 8⟩])]

structure Prepared (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 8#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rdi = s.regs.get .rsp + 96#64
  input : t.regs.get .rsi = s.regs.get .rsp
  savedOutput : t.regs.get .rbp = s.regs.get .rbp
  memory : t.mem = s.mem
  live : t.ms = none

theorem prepare_affine_effect (s : Cpu) (live : s.ms = none) : Prepared s (execute prepareAffine s) := by
  let first := step (leaq .rdi .rsp 96#64 5) s
  have one : first = {s with
      regs := s.regs.set .rdi (s.regs.get .rsp + 96#64)
      rip := s.rip + 5#64} := by
    unfold first leaq
    rw [step_lea .q .rdi _ live rfl]
    simp [Value.writeView_q, Ea.offset]
  have ready : first.ms = none := by rw [one]; exact live
  change Prepared s (step (move .rsi .rsp) first)
  rw [move_effect _ _ _ ready, one]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, live]

structure AffineArguments (base : Val) (s : Cpu) : Prop where
  target : (affineState s).rip = base + 0x1ce0#64
  stack : (affineState s).regs.get .rsp = s.regs.get .rsp - 8#64
  output : (affineState s).regs.get .rdi = s.regs.get .rsp + 96#64
  input : (affineState s).regs.get .rsi = s.regs.get .rsp
  savedOutput : (affineState s).regs.get .rbp = s.regs.get .rbp
  memory : (affineState s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x38#64)
  live : (affineState s).ms = none

theorem affine_arguments {base : Val} {s : Cpu} (live : s.ms = none)
    (pc : s.rip = base + 0x2b#64) (canonicalTarget : canonical (base + 0x1ce0#64) = true) :
    AffineArguments base s := by
  let t := execute prepareAffine s
  have setup := prepare_affine_effect s live
  have childPC : t.rip + 5#64 + 0x1ca8#64 = base + 0x1ce0#64 := by
    rw [show t.rip = _ from setup.pc, pc]
    bv_omega
  have returnPC : t.rip + 5#64 = base + 0x38#64 := by
    rw [show t.rip = _ from setup.pc, pc]
    bv_omega
  constructor
  all_goals simp only [affineState, affineBranch, step_call_rel _ setup.live (childPC.symm ▸ canonicalTarget)]
  · exact childPC
  · rw [Regs.get_set_same, setup.stack]
    rfl
  · rw [Regs.get_set_ne _ _ _ _ (by decide), setup.output]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), setup.input]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), setup.savedOutput]
  · change t.mem.writeSize .q (t.regs.get .rsp - 8#64) (t.rip + 5#64) = _
    rw [show t.mem = _ from setup.memory, show t.regs.get .rsp = _ from setup.stack, returnPC]
  · exact setup.live

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem prepare_affine_checked : checkPath 0x2b prepareAffine = true := by decide +kernel

theorem affine_branch_checked : decodeAt affineSite = some affineBranch := by decide +kernel

theorem affine_prefix {base : Val} {s : Cpu} {a : Authority} (live : s.ms = none)
    (pc : s.rip = base + 0x2b#64)
    (loadedText : loaded instructions base s) (code : CodeAuthority instructions base a)
    (grants : DataGrants a prepareAffine s)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (affineCallEvents s) (affineState s) := by
  have setup := prepare_affine_effect s live
  let t := execute prepareAffine s
  have pre := path_replay prepare_affine_checked pc loadedText code grants setup.live
  have checked : Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions affineSite =
      some affineBranch := affine_branch_checked
  have atCall : t.rip = base + BitVec.ofNat 64 affineSite := by
    rw [show t.rip = _ from setup.pc, pc, BitVec.add_assoc]
    rfl
  have fetched := fetch_loaded (pre.keeps_code ⟨code.code, code.separate⟩ loadedText)
    atCall (by decide : affineSite < 2 ^ 64) checked
  have permitted : PermittedAccesses a t affineBranch [⟨true, t.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, inside, rfl⟩
      change j < 5 at inside
      rw [atCall, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by change 0x33 + j < 0xd3; omega)
    · intro access selected p hp
      rcases List.mem_singleton.mp selected with rfl
      exact slot p (by simpa only [show t.regs.get .rsp = _ from setup.stack] using hp)
  exact pre.append (wrapper_step setup.live fetched (.call 0x1ca8#64) rfl permitted)

end Discv5.Imported.Secp256k1Decompress.X86_64
