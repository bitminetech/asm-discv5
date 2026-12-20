import ImportedProofs.Secp256k1Sign.HashX86_64

namespace Discv5.IDSign.X86_64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.Bucket.X86_64 (writeN_outside)
open AES128GHASH.RV64 (octets)

def setup : List Instr :=
  [move .rdi .rbx, ⟨.lea .q .rsi {base := some .rsp,disp := 160}, 8⟩,move .rdx .r15]

def jump (layout : LinkLayout) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (signOffset layout - 142))),5⟩

theorem setup_decoded (layout : LinkLayout) :
    [123,126,134,137].map (decodeAt layout) = (setup ++ [jump layout]).map some := by
  cases layout <;> decide +kernel

def invoke (layout : LinkLayout) (s : Cpu) := step (jump layout) (execute setup s)

structure Dispatched (layout : LinkLayout) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofInt 64 (signOffset layout)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  key : t.regs.get .rdi = s.regs.get .rbx
  digest : t.regs.get .rsi = s.regs.get .rsp + 160#64
  output : t.regs.get .rdx = s.regs.get .r15
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 142#64)
  live : t.ms = none

theorem dispatch (layout : LinkLayout) (base : Val) (s : Cpu)
    (pc : s.rip = base + 123#64) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (signOffset layout)) = true) :
    Dispatched layout base s (invoke layout s) := by
  let off := BitVec.ofInt 64 (signOffset layout - 142)
  have j : (execute setup s).rip + 5#64 + off = base + BitVec.ofInt 64 (signOffset layout) := by
    simp only [setup,execute,List.foldl_cons,List.foldl_nil]
    rw [move_effect _ .rdi .rbx live,step_lea .q .rsi _ (by exact live) rfl,
      move_effect _ .rdx .r15 (by exact live)]
    simp only [pc,BitVec.add_assoc]
    cases layout <;> rfl
  have go : (execute setup s).ms = none := by
    simp only [setup,execute,List.foldl_cons,List.foldl_nil]
    rw [move_effect _ .rdi .rbx live,step_lea .q .rsi _ (by exact live) rfl,
      move_effect _ .rdx .r15 (by exact live)]
    exact live
  rw [invoke,jump,step_call_rel off go (j.symm ▸ target),j]
  simp only [setup,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rbx live,step_lea .q .rsi _ (by exact live) rfl,
    move_effect _ .rdx .r15 (by exact live)]
  constructor <;> simp (config := {decide := true}) [Ea.offset,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc,pc,live]

theorem arguments_ready {layout base s t x} (h : Dispatched layout base s t)
    (input : AtSigner (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rsp + 160#64) x)
    (apart : ∀ i < 32, ∀ j < 8,
      s.regs.get .rbx + BitVec.ofNat 64 i ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) :
    AtSigner (byteView t.mem) (t.regs.get .rdi) (t.regs.get .rsi) x := by
  have frame (p : Val)
      (away : ∀ i < 32, ∀ j < 8, p + BitVec.ofNat 64 i ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) :
      octets (byteView t.mem) p 32 = octets (byteView s.mem) p 32 := by
    simp only [octets, byteView_read]
    apply List.map_congr_left
    intro i hi
    rw [h.memory,Mem.writeSize,show Size.q.bytes = 8 from rfl,
      writeN_outside _ _ _ _ _ (away i (List.mem_range.mp hi))]
  have above : ∀ i < 32, ∀ j < 8, s.regs.get .rsp + 160#64 + BitVec.ofNat 64 i ≠
      s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j := by
    intro i hi j hj
    simp only [← BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    bv_omega
  rw [h.key,h.digest]
  exact ⟨(frame _ apart).trans input.privateKey,(frame _ above).trans input.digest⟩

end Discv5.IDSign.X86_64
