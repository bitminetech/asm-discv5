import ImportedProofs.Secp256k1Sign.RecordArgsRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Crypto.ARM64.Imported (allPerm_true_iff)
abbrev StepOp := Crypto.AES128CTR.RISCV64.Op

set_option maxRecDepth 36000
set_option maxHeartbeats 2400000

def scale : StepOp := .core (.mul false 5 19 5)

def starter := ordinary ⟨.addi 19 0 0,2⟩
def loadCount := ordinary ⟨.load .double 5 9 496,4⟩
def testIndex := ordinary ⟨.branch .geu 19 5 48,4⟩
def stride := ordinary ⟨.addi 5 0 96,4⟩
def tableAddress := ordinary ⟨.addi 6 9 504,4⟩
def current := ordinary ⟨.add 20 6 5,4⟩
def increment := ordinary ⟨.addi 19 19 1,2⟩
def back := ordinary ⟨.jump (-50),2⟩

def begins : List (Nat × StepOp) := [(0x28,starter)]
def gate : List (Nat × StepOp) := [(0x2a,loadCount),(0x2e,testIndex)]
def locate : List (Nat × StepOp) := [(0x32,stride),(0x36,scale),(0x3a,tableAddress),(0x3e,current)]
def advance : List (Nat × StepOp) := [(0x5a,increment),(0x5c,back)]

def slice (l : LinkLayout) (i n : Nat) := ((sites l).drop i).take n

def projectAt (site : Site) : Nat × Option StepOp :=
  (site.offset,aesInstruction (site.encoding.width,site.instr))

def expectedAt (pair : Nat × StepOp) := (pair.1,some pair.2)

theorem loop_decode (l : LinkLayout) :
    (slice l 18 1).map projectAt = begins.map expectedAt ∧
    (slice l 19 2).map projectAt = gate.map expectedAt ∧
    (slice l 21 4).map projectAt = locate.map expectedAt ∧
    (slice l 31 2).map projectAt = advance.map expectedAt := by
  cases l <;> exact ⟨rfl,rfl,rfl,rfl⟩

def execute (code : List (Nat × StepOp)) (s : CPU) :=
  code.foldl (fun q pair => pair.2.step q) s

def AccessReady (s : CPU) (op : StepOp) :=
  op.accesses s = [.fetch s.pc op.width] ∨
  ∃ accesses, op.accesses s = .fetch s.pc op.width :: accesses ∧
    ∀ a ∈ accesses, a.permitted s.mem = true

def Follows (base : Addr) : List (Nat × StepOp) → CPU → Prop
  | [], _ => True
  | (off,op) :: rest, s =>
    s.pc = base + BitVec.ofNat 64 off ∧ AccessReady s op ∧ Follows base rest (op.step s)

theorem CallerCode.single {l : LinkLayout} {s : CPU} {site : Site} {op : StepOp}
    (loader : CallerCode l s) (mem : site ∈ sites l)
    (pc : s.pc = linkedAddress l + BitVec.ofNat 64 site.offset)
    (projection : aesInstruction (site.encoding.width,site.instr) = some op)
    (allowed : AccessReady s op) : VirtualLocalAt l (linkedAddress l) s site op := by
  obtain ⟨aligned,fetch,bits⟩ := loader.instructions site mem
  have supported := List.all_eq_true.mp (local_supported l) site mem
  simp only [checkedOp,projection,Bool.and_eq_true,beq_iff_eq] at supported
  have bounds := site_fetch_bytes l site mem
  have same : ({s with pc := linkedAddress l + BitVec.ofNat 64 site.offset} : CPU) = s := by rw [← pc]
  refine ⟨mem,pc,projection,pc ▸ aligned,same ▸ fetch,by rw [pc];exact bits,supported.2,supported.1,?_⟩
  have front : (Access.fetch s.pc op.width).permitted s.mem = true := by
    simp only [Access.permitted,Bool.and_eq_true,beq_iff_eq]
    refine ⟨pc ▸ aligned,(allPerm_true_iff s.mem (·.x) s.pc op.width).mpr ?_⟩
    intro j fit
    rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
    exact loader.executable _ (by omega)
  intro a h
  rcases allowed with only | ⟨rest,more,perms⟩
  · rw [only,List.mem_singleton] at h
    exact h.symm ▸ front
  rw [more,List.mem_cons] at h
  exact h.elim (fun eq => eq.symm ▸ front) (perms _)

theorem follow_path {l : LinkLayout} {s : CPU} {block : List Site} {ops : List (Nat × StepOp)}
    (loader : CallerCode l s) (inc : ∀ site ∈ block, site ∈ sites l)
    (decoded : block.map projectAt = ops.map expectedAt)
    (ready : Follows (linkedAddress l) ops s) :
    LogicalLocalPath l (linkedAddress l) s block (execute ops s) := by
  induction block generalizing ops s with
  | nil =>
    cases ops with
    | nil => exact .nil _
    | cons => contradiction
  | cons site tail ih =>
    cases ops with
    | nil => contradiction
    | cons pair rest =>
      rcases pair with ⟨off,op⟩
      simp only [List.map_cons,List.cons.injEq,projectAt,expectedAt,Prod.mk.injEq] at decoded
      obtain ⟨pc,ok,next⟩ := ready
      have step := loader.single (inc _ (by simp)) (decoded.1.1.symm ▸ pc) decoded.1.2 ok
      exact .cons step (ih (loader.after step) (fun _ h => inc _ (List.mem_cons_of_mem _ h))
        decoded.2 next)

theorem follow_slice {l : LinkLayout} {s : CPU} {i n : Nat} {ops : List (Nat × StepOp)}
    (loader : CallerCode l s) (decoded : (slice l i n).map projectAt = ops.map expectedAt)
    (ready : Follows (linkedAddress l) ops s) :
    LogicalLocalPath l (linkedAddress l) s (slice l i n) (execute ops s) :=
  follow_path loader (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)) decoded ready

end Discv5.RecordBuild.RISCV64
