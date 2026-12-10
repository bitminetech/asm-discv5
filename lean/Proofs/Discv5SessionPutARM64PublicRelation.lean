import Proofs.Discv5SessionPutARM64FindReturnTrace
import Proofs.Discv5SessionPutARM64RawPublic
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Public call state fixes addresses, lookup-visible fields and scan markers;
secret key byte values need not match except where they overlap fixed public data. -/
structure CallPublicEq (a b : State) : Prop where
  lookup : RawFindPublicEq (linkedFind a) (linkedFind b)
  sp : a.sp = b.sp
  registers : ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 28) →
    a.readReg64 (.gpr r) = b.readReg64 (.gpr r)

theorem find_return_public_relation_trace {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (15 : Site)) (pb : b.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry (linkedFind a)) (eb : Discv5.SessionFind.ARM64.Entry (linkedFind b))
    (pub : CallPublicEq a b)
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind a) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind b) stop)
    (ctxA : (linkedFind a).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind a))
    (ctxB : (linkedFind b).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind b))
    (sepA : ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack (linkedFind a)).Contains (sitePC base i + BitVec.ofNat 64 j))
    (sepB : ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack (linkedFind b)).Contains (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ head ta tb, Replay base stop a head ta ∧ Replay base stop b head tb ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      (sitePC base (38 : Site) ≠ stop →
       Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) →
       Discv5.Copy.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) →
       ¬Discv5.Copy.ARM64.Within ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))).pc 48 stop →
       ¬Discv5.Copy.ARM64.Within ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))).pc 48 stop →
       (∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) →
       ∃ mid ua ub, Replay base stop a mid ua ∧ Replay base stop b mid ub ∧
         ua.pc = sitePC base (39 : Site) ∧ ub.pc = sitePC base (39 : Site) ∧
         (ImageLoaded base ua.mem → ImageLoaded base ub.mem →
          ∃ next va vb, Replay base stop a next va ∧ Replay base stop b next vb ∧
            va.pc = sitePC base (42 : Site) ∧ vb.pc = sitePC base (42 : Site) ∧
            (Discv5.Copy.ARM64.Entry ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7128#64))) →
             Discv5.Copy.ARM64.Entry ((vb.writeReg64 .lr (vb.pc+4#64)).setPC (vb.pc+(-7128#64))) →
             ¬Discv5.Copy.ARM64.Within ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7128#64))).pc 48 stop →
             ¬Discv5.Copy.ARM64.Within ((vb.writeReg64 .lr (vb.pc+4#64)).setPC (vb.pc+(-7128#64))).pc 48 stop →
             ImageLoaded base va.mem → ImageLoaded base vb.mem → va.status = .Running → vb.status = .Running →
             sitePC base (42 : Site) ≠ stop →
             ∃ partTrace qa qb, Replay base stop a partTrace qa ∧ Replay base stop b partTrace qb ∧
               qa.pc = sitePC base (43 : Site) ∧ qb.pc = sitePC base (43 : Site) ∧
               (WriteReady base stop qa → WriteReady base stop qb →
                ∃ full za zb, Replay base stop a full za ∧ Replay base stop b full zb ∧
                  za.pc = (finalWriteMem qa).read64 (qa.sp+8#64) ∧ zb.pc = (finalWriteMem qb).read64 (qb.sp+8#64) ∧ za.readReg64 .x0 = zb.readReg64 .x0)))) := by
  have word : (linkedFind a).mem.read64 (Discv5.SessionFind.ARM64.context (linkedFind a)) =
      (linkedFind b).mem.read64 (Discv5.SessionFind.ARM64.context (linkedFind b)) := by
    have table := pub.lookup.tableAddress
    simp only [Discv5.SessionFind.ARM64.table] at table
    bv_omega
  exact find_select_return_public_trace la lb ra rb pa pb outside ea eb (raw_find_public_eq pub.lookup) stopA stopB ctxA ctxB sepA sepB stops
    word pub.lookup.markers pub.sp pub.registers

end Discv5.SessionPut.ARM64
