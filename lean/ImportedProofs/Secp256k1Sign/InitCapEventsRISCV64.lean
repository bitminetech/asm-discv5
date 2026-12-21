import ImportedProofs.Secp256k1Sign.InitEventsRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary wrapperObservations scalarTrace scalar_observations)
open Discv5.Reseed.RISCV64 (fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 6500000
set_option maxRecDepth 46000

def lanTrace (pc q d : Addr) :=
  fetchGranules pc 4 ++ [Access.read (q+144) .double] ++
  (fetchGranules (pc+4) 4 ++ [] ++
   (fetchGranules (pc+4+4) 4 ++ [Access.write (d+32) .double] ++
    (fetchGranules (pc+4+4+4) 2 ++ [] ++ (fetchGranules (pc+4+4+4+2) 4 ++ [] ++ []))))

def capTrace (pc q d src dst : Addr) (move : Bool) :=
  fetchGranules pc 4 ++ [Access.read (q+src) .double] ++
  (fetchGranules (pc+4) 4 ++
   (fetchGranules (pc+4+4) 4 ++
    ((if move then fetchGranules (pc+12) 2 else []) ++
      (fetchGranules (pc+14) 4 ++ [Access.write (d+dst) .double]))))

theorem cap_events (s : CPU) (src bound dst v : Addr)
    (read : s.mem.read64 (s.reg 9 + src) = v) :
    scalarTrace s (capOps src bound dst (decide (bound < v))) =
      capTrace s.pc (s.reg 9) (s.reg 7) src dst (decide (bound < v)) := by
  have ult : bound.ult v = decide (bound < v) := by simp [BitVec.ult]; rfl
  simp (config := {decide := true}) [CPU.reg] at read
  by_cases cmp : bound < v <;>
    simp (config := {decide := true}) [scalarTrace,capTrace,capOps,Instruction.step,CPU.advance,
      CPU.put,CPU.reg,Width.load,Branch.taken,BitVec.add_assoc,Op.accesses,read,ult,cmp]

theorem copy_public {s t : CPU} (pc : s.pc = t.pc) (q : s.reg 9 = t.reg 9)
    (p : s.reg 18 = t.reg 18) :
    scalarTrace s copyLimits = scalarTrace t copyLimits := by
  simp (config := {decide := true}) [CPU.reg] at q p
  simp (config := {decide := true}) [scalarTrace,copyLimits,Instruction.step,CPU.advance,
    CPU.put,CPU.reg,CPU.write,Op.accesses,pc,q,p]

theorem scalar_prefix {code : List Site} {ops : List Instruction} (s : CPU) (tail : List Site)
    (projected : code.map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      ops.map (some ∘ ordinary))
    (widths : code.map (·.encoding.width) = ops.map (·.bytes)) :
    wrapperObservations s (code ++ tail) =
      scalarTrace s ops ++ wrapperObservations (evalOps s ops) tail := by
  induction code generalizing s ops with
  | nil => cases ops with
    | nil => rfl
    | cons => contradiction
  | cons i rest ih =>
    cases ops with
    | nil => contradiction
    | cons op more =>
      simp only [List.map_cons,List.cons.injEq,Function.comp_apply] at projected widths
      simp only [List.cons_append,wrapperObservations,projected.1,scalarTrace,List.append_assoc]
      rw [ih ((ordinary op).step s) projected.2 widths.2,widths.1]
      rfl

def capCode (l : LinkLayout) (m : Bool) (n : Nat) :=
  ((sites l).drop n).take 3 ++ (if m then ((sites l).drop (n+3)).take 1 else []) ++
    ((sites l).drop (n+4)).take 1

def observedOps (s : CPU) : List (Nat × Crypto.AES128CTR.RISCV64.Op) → List Access
  | [] => []
  | (n, op) :: rest => fetchGranules s.pc n ++ (op.accesses s).drop 1 ++ observedOps (op.step s) rest

theorem lan_events (v : CPU) :
    observedOps v ([4,4,4,2,4].zip flagOps) = lanTrace v.pc (v.reg 9) (v.reg 7) := by
  simp (config := {decide := true}) [observedOps,flagOps,lanTrace,ordinary,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write]

theorem limits_trace (l : LinkLayout) (a b : Bool) (s : CPU) :
    let t := evalOps s copyLimits
    let u := evalOps t (capOps 128 32 16 a)
    let v := evalOps u (capOps 136 128 24 b)
    wrapperObservations s (limits l a b) =
      scalarTrace s copyLimits ++ (scalarTrace t (capOps 128 32 16 a) ++
        (scalarTrace u (capOps 136 128 24 b) ++ lanTrace v.pc (v.reg 9) (v.reg 7))) := by
  have split : limits l a b = ((sites l).drop 40).take 9 ++
      (capCode l a 49 ++ (capCode l b 54 ++ ((sites l).drop 59).take 5)) := by
    cases l <;> cases a <;> cases b <;> rfl
  have last (v : CPU) : wrapperObservations v (((sites l).drop 59).take 5) =
      lanTrace v.pc (v.reg 9) (v.reg 7) := by
    rw [← lan_events]
    cases l <;> rfl
  rw [split,scalar_prefix (ops := copyLimits) _ _ (by cases l <;> rfl) (by cases l <;> rfl),
    scalar_prefix (ops := capOps 128 32 16 a) _ _ (by cases l <;> cases a <;> rfl) (by cases l <;> cases a <;> rfl),
    scalar_prefix (ops := capOps 136 128 24 b) _ _ (by cases l <;> cases b <;> rfl) (by cases l <;> cases b <;> rfl),
    last]

end Discv5.Init.RISCV64
