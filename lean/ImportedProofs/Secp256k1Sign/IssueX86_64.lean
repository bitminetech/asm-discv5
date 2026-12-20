import ImportedProofs.Secp256k1Sign.PreparedX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants move_effect)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (DataByte byteView byteView_read Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Bucket.X86_64 (read_word_unchanged read_write_word)
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

theorem setup_pc {s : Cpu} {base : Val} (pc : s.rip = base + 123#64) (live : s.ms = none) :
    (execute setup s).rip = base + 137#64 ∧ (execute setup s).ms = none ∧
    (execute setup s).regs.get .rsp = s.regs.get .rsp := by
  simp only [setup, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rbx live, step_lea .q .rsi _ (by exact live) rfl,
    move_effect _ .rdx .r15 (by exact live)]
  simp (config := {decide := true}) [pc, BitVec.add_assoc, live, Regs.get_set_ne]

structure SignProtection (scope : BorrowScope) (s : Cpu) : Prop where
  key : ∀ i < 32, scope.protected (s.regs.get .rbx + BitVec.ofNat 64 i)
  hash : ∀ i < 32, scope.protected (s.regs.get .rsp + 160#64 + BitVec.ofNat 64 i)
  spill : ∀ i < 8, scope.protected (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 i)
  apart : ∀ i < 32, ∀ j < 8,
    s.regs.get .rbx + BitVec.ofNat 64 i ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j

theorem Dispatched.issued {s child : Cpu} {base : Val} {layout : LinkLayout}
    {x : Input} {scope : BorrowScope} {actual : Mem}
    (call : Dispatched layout base s child) (held : SignProtection scope s)
    (agree : KeepsBorrowed scope child.mem.read actual.read)
    (input : AtSigner (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rsp + 160#64) x)
    (exit : canonical (base + 153#64) = true) :
    Issued layout base s x {child with mem := actual} := by
  have args := arguments_ready call input held.apart
  have bytes (p : Val) (protectedBytes : ∀ i < 32, scope.protected (p + BitVec.ofNat 64 i)) :
      octets (byteView actual) p 32 = octets (byteView child.mem) p 32 := by
    simp only [octets, byteView_read]
    apply List.map_congr_left
    intro i hi
    rw [agree _ (protectedBytes i (List.mem_range.mp hi))]
  refine ⟨call.pc, call.stack, call.key, call.digest, call.output, call.live, ?_, ?_, exit⟩
  · change actual.readSize .q (child.regs.get .rsp) = _
    rw [call.stack, read_word_unchanged _ (fun i hi => agree _ (held.spill i hi)), call.memory]
    exact read_write_word _ _ _
  · change AtSigner (byteView actual) (child.regs.get .rdi) (child.regs.get .rsi) x
    rw [call.key, call.digest] at args ⊢
    exact ⟨(bytes _ held.key).trans args.privateKey, (bytes _ held.hash).trans args.digest⟩

def issueTrace (layout : LinkLayout) (s : Cpu) :=
  let ready := execute setup s
  parentTrace setup s ++
    [(ready.rip, Edge.sign.branch layout, [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]

theorem issue_signer {s : Cpu} {base : Val} {layout : LinkLayout}
    {parent : Authority} {outer : BorrowScope} {x : Input}
    (pc : s.rip = base + 123#64) (live : s.ms = none)
    (image : loaded (chunks layout) base s)
    (code : CodeAuthority (chunks layout) base parent)
    (rights : ScopedAuthority outer parent)
    (text : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (grants : DataGrants parent setup s)
    (spill : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ parent.writable p)
    (target : canonical (base + BitVec.ofInt 64 (signOffset layout)) = true)
    (exit : canonical (base + 153#64) = true)
    (held : SignProtection outer s)
    (input : AtSigner (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rsp + 160#64) x)
    (env : Environment outer) (tick : Nat) :
    ∃ child, LinkedSchedule (family base layout) parent env tick s (issueTrace layout s) child ∧
      Issued layout base s x child ∧ KeepsBorrowed outer (invoke layout s).mem.read child.mem.read := by
  obtain ⟨atCall, running, sp⟩ := setup_pc pc live
  have path := path_replay (signer_setup_supported layout) pc image code grants running
  have ready := path.keeps_code ⟨code.code, code.separate⟩ image
  have grant : ∀ p, DataByte ⟨true, (execute setup s).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ parent.writable p := by rw [sp]; exact spill
  have call := Edge.sign.replay (layout := layout) (base := base) atCall running ready code grant target
  have exactCall : Edge.sign.enter layout base (execute setup s) = invoke layout s := by
    exact (Edge.sign.enter_effect layout base (execute setup s) running atCall target).symm
  rw [exactCall] at call
  obtain ⟨mem, scheduled, agree⟩ := (path.append call).scheduled env rights
    (fun _ i hi => text i hi) tick s.mem (KeepsBorrowed.refl _ _)
  exact ⟨_, scheduled, (dispatch layout base s pc live target).issued held agree input exit, agree⟩

end Discv5.IDSign.X86_64
