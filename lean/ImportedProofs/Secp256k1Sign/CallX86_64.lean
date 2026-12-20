import ImportedProofs.Secp256k1Sign.ReplayX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (PayloadPart copySetup copy_setup_effect digestSetup digest_setup_effect)


open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)

inductive Edge where
  | domain | challenge | ephemeral | destination | digest | sign

def Edge.offset : Edge → Nat
  | .domain => 0x2f
  | .challenge => 0x3f
  | .ephemeral => 0x4f
  | .destination => 0x5f
  | .digest => 0x76
  | .sign => 0x89

def Edge.destinationOffset (layout : LinkLayout) : Edge → Int
  | .digest => -0x1110
  | .sign => signOffset layout
  | _ => -0x1300

def Edge.branch (edge : Edge) (layout : LinkLayout) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (edge.destinationOffset layout - (Int.ofNat edge.offset + 5)))), 5⟩

def Edge.enter (edge : Edge) (layout : LinkLayout) (base : Val) (s : Cpu) : Cpu := {
  s with
  regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
  mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (edge.offset + 5))
  rip := base + BitVec.ofInt 64 (edge.destinationOffset layout)
}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem Edge.checked (edge : Edge) (layout : LinkLayout) :
    decodeAt layout edge.offset = some (edge.branch layout) ∧
      edge.offset + 5 ≤ byteLength (chunks layout) ∧ edge.offset < 2 ^ 64 := by
  cases edge <;> cases layout <;> decide +kernel

theorem Edge.enter_effect (edge : Edge) (layout : LinkLayout) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 edge.offset)
    (canonicalEntry : canonical (base + BitVec.ofInt 64 (edge.destinationOffset layout)) = true) :
    step (edge.branch layout) s = edge.enter layout base s := by
  let disp := BitVec.ofInt 64 (edge.destinationOffset layout - (Int.ofNat edge.offset + 5))
  have target : s.rip + 5#64 + disp = base + BitVec.ofInt 64 (edge.destinationOffset layout) := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    cases edge <;> cases layout <;> rfl
  rw [Edge.branch, step_call_rel disp live (target.symm ▸ canonicalEntry), target, pc, Edge.enter,
    BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem Edge.replay (edge : Edge) {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 edge.offset) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grant : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p)
    (canonicalEntry : canonical (base + BitVec.ofInt 64 (edge.destinationOffset layout)) = true) :
    LinkedReplay (family base layout) a s
      [(s.rip, edge.branch layout, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] (edge.enter layout base s) := by
  obtain ⟨decoded, size, fit⟩ := edge.checked layout
  have allowed : PermittedAccesses a s (edge.branch layout) [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, within, rfl⟩
      change i < 5 at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    · intro access hit p touched
      have eq := List.mem_singleton.mp hit
      subst access
      exact grant p touched
  rw [← edge.enter_effect layout base s live pc canonicalEntry]
  exact wrapper_step (layout := layout) live (fetch_loaded image pc fit decoded) (.call _) rfl allowed

end Discv5.IDSign.X86_64
