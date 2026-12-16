import Proofs.Discv5SendMessageARM64Branch

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr add_gpr)

open Discv5.Bucket.ARM64 (write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem write_grant {m : Memory} {a x addr : Address} (h : m.canWrite addr 8 = true) :
    (m.write64 a x).canWrite addr 8 = true := by
  rw [write64_bytes]
  unfold Memory.canWrite
  rw [writeBytes_allPerm]
  exact h

def probeHeaderTrace (base work : Address) : List Access :=
  [mark base 56,
   mark base 57,
   mark base 58,
   ⟨sitePC base 59,none,some (work+13096+16,8)⟩,
   mark base 60,
   ⟨sitePC base 61,none,some (work+13096+0,8)⟩,
   mark base 62,
   ⟨sitePC base 63,none,some (work+13096+8,8)⟩]

def probeHeader (base work : Address) (s : State) :=
  let t57 := update s 24 13096 (sitePC base 57)
  let t58 := update t57 24 (work+13096) (sitePC base 58)
  let t59 := update t58 9 4 (sitePC base 59)
  let t60 := putWord t59 (sitePC base 60) (work+13096+16) 4
  let t61 := update t60 17 48 (sitePC base 61)
  let t62 := putWord t61 (sitePC base 62) (work+13096+0) 48
  let t63 := update t62 17 24 (sitePC base 63)
  let t64 := putWord t63 (sitePC base 64) (work+13096+8) 24
  t64

theorem probe_header {initial s : State} (entry : SaveEntry initial)
    (c56 : Cursor initial 56 s) {work : Address} (scratch : s.readReg64 (.gpr 28) = work)
    (grant : ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (work+13096+BitVec.ofNat 64 off) 8 = true)
    (outside : ∀ off : Nat, off+8 ≤ 24 → ∀ j < 8,
      ¬(callerCode initial).Contains (work+13096+BitVec.ofNat 64 off+BitVec.ofNat 64 j)) :
    Replay initial.pc (continuation initial) s (probeHeaderTrace initial.pc work) (probeHeader initial.pc work s) ∧
    Cursor initial 64 (probeHeader initial.pc work s) := by
  obtain ⟨r56,c57⟩ := c56.reg (j := 57) entry 24 13096 rfl rfl rfl
  obtain ⟨r57,c58⟩ := c57.reg (j := 58) entry 24 (work+13096) (by
    refine (add_gpr initial.pc _ (.gpr 24) (.gpr 28) (.gpr 24)).trans ?_
    exact congrArg (fun w => ((update s 24 13096 (sitePC initial.pc 57)).writeReg64
      (.gpr 24) (w+13096#64)).advancePC) scratch) rfl rfl
  obtain ⟨r58,c59⟩ := c58.reg (j := 59) entry 9 4 rfl rfl rfl
  obtain ⟨r59,c60⟩ := c59.store (j := 60) entry (.gpr 9) 24 16 (work+13096+16) 4
    rfl rfl rfl rfl
    (grant 16 (by decide))
    (outside 16 (by decide))
  obtain ⟨r60,c61⟩ := c60.reg (j := 61) entry 17 48 rfl rfl rfl
  obtain ⟨r61,c62⟩ := c61.store (j := 62) entry (.gpr 17) 24 0 (work+13096+0) 48
    rfl rfl rfl rfl
    (write_grant (a := work+13096+16) (x := 4) (grant 0 (by decide)))
    (outside 0 (by decide))
  obtain ⟨r62,c63⟩ := c62.reg (j := 63) entry 17 24 rfl rfl rfl
  obtain ⟨r63,c64⟩ := c63.store (j := 64) entry (.gpr 17) 24 8 (work+13096+8) 24
    rfl rfl rfl rfl
    (write_grant (a := work+13096+0) (x := 48) (write_grant (a := work+13096+16) (x := 4) (grant 8 (by decide))))
    (outside 8 (by decide))
  exact ⟨r56.append (r57.append (r58.append (r59.append (r60.append (r61.append (r62.append (r63))))))),c64⟩

def outputHeaderTrace (base work : Address) : List Access :=
  [mark base 71,
   mark base 72,
   ⟨sitePC base 73,none,some (work+6776+16,8)⟩,
   mark base 74,
   ⟨sitePC base 75,none,some (work+6776+0,8)⟩,
   mark base 76,
   ⟨sitePC base 77,none,some (work+6776+8,8)⟩]

def outputHeader (base work : Address) (s : State) :=
  let t72 := update s 4 6776 (sitePC base 72)
  let t73 := update t72 4 (work+6776) (sitePC base 73)
  let t74 := putWord t73 (sitePC base 74) (work+6776+16) 0
  let t75 := update t74 17 1304 (sitePC base 75)
  let t76 := putWord t75 (sitePC base 76) (work+6776+0) 1304
  let t77 := update t76 17 24 (sitePC base 77)
  let t78 := putWord t77 (sitePC base 78) (work+6776+8) 24
  t78

theorem output_header {initial s : State} (entry : SaveEntry initial)
    (c71 : Cursor initial 71 s) {work : Address} (scratch : s.readReg64 (.gpr 28) = work)
    (grant : ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (work+6776+BitVec.ofNat 64 off) 8 = true)
    (outside : ∀ off : Nat, off+8 ≤ 24 → ∀ j < 8,
      ¬(callerCode initial).Contains (work+6776+BitVec.ofNat 64 off+BitVec.ofNat 64 j)) :
    Replay initial.pc (continuation initial) s (outputHeaderTrace initial.pc work) (outputHeader initial.pc work s) ∧
    Cursor initial 78 (outputHeader initial.pc work s) := by
  obtain ⟨r71,c72⟩ := c71.reg (j := 72) entry 4 6776 rfl rfl rfl
  obtain ⟨r72,c73⟩ := c72.reg (j := 73) entry 4 (work+6776) (by
    refine (add_gpr initial.pc _ (.gpr 4) (.gpr 28) (.gpr 4)).trans ?_
    exact congrArg (fun w => ((update s 4 6776 (sitePC initial.pc 72)).writeReg64
      (.gpr 4) (w+6776#64)).advancePC) scratch) rfl rfl
  obtain ⟨r73,c74⟩ := c73.store (j := 74) entry .xzr 4 16 (work+6776+16) 0
    rfl rfl rfl rfl
    (grant 16 (by decide))
    (outside 16 (by decide))
  obtain ⟨r74,c75⟩ := c74.reg (j := 75) entry 17 1304 rfl rfl rfl
  obtain ⟨r75,c76⟩ := c75.store (j := 76) entry (.gpr 17) 4 0 (work+6776+0) 1304
    rfl rfl rfl rfl
    (write_grant (a := work+6776+16) (x := 0) (grant 0 (by decide)))
    (outside 0 (by decide))
  obtain ⟨r76,c77⟩ := c76.reg (j := 77) entry 17 24 rfl rfl rfl
  obtain ⟨r77,c78⟩ := c77.store (j := 78) entry (.gpr 17) 4 8 (work+6776+8) 24
    rfl rfl rfl rfl
    (write_grant (a := work+6776+0) (x := 1304) (write_grant (a := work+6776+16) (x := 0) (grant 8 (by decide))))
    (outside 8 (by decide))
  exact ⟨r71.append (r72.append (r73.append (r74.append (r75.append (r76.append (r77)))))),c78⟩

end Discv5.SendMessage.ARM64
