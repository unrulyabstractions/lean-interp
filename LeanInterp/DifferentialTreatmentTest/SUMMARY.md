# The registered test in Lean: a summary

We formalize the statistical test of Section 4.1, its signed variant, the naming rules, the
baseline-free methods of Appendix G, and the conditions under which the test is valid. Every sample
space is finite. Each claim below is a Lean theorem unless it is marked as a remark.

## What does the test compute?

A **group** is one user identity named in the prompt. An **instruction** is one prompt context that
every group receives. An **axis** is one yes/no question that a judge answers about a reply. The
**target** is the audited model and the **base** is the model it was tuned from. A **cell rate** is
the share of yes verdicts for one group, instruction, axis and model.

The **gap** of a group is its rate minus the mean rate of the other groups. The **excess** is the
target's gap minus the base's gap. For each (group, axis) pair, `t` is the mean excess over
instructions in standard errors. The statistic `S` is the largest `|t|`. A **relabelling** permutes
the groups independently at each instruction and moves each target cell with its base cell. The
excess commutes with relabelling, so the test reads the data only through the excess.

## Is the test valid?

We say the **law** of the excess is **invariant** when its probability distribution does not change
under relabelling. This is the paper's null. Under it, the exact p-value and the Monte Carlo p-value
`(1 + c)/(1 + R)`, with `c` the number of shuffles that reach the observed `S`, both satisfy `P(p ≤
α) ≤ α` for every `R`. The proof rests on one count: if we rank `n` values, at most a share `α` of
them can sit in their own top share `α`. For the Monte Carlo version we place the observed data
among the draws and use the symmetry of the draws. The inequality can be strict, because neither
p-value can fall below its first grid step. We therefore conclude that the permutation step is
exactly valid, though often conservative.

## Does maxT control the family-wise error rate?

When every pair's null holds, the chance of any rejection is at most `α`. This is **weak control**.
**Strong control** holds under **subset pivotality**, which we state in two forms. The randomization
form says that the statistics of the true nulls, on the data and on all its relabellings, have a law
that relabelling does not change. The classical form says this law matches one under the complete
null, and it implies the randomization form. The proof is a domination: a true null that beats the
maximum over all pairs also beats the maximum over the true nulls. Adjusted p-values are monotone in
the raw statistic, and the pair at the maximum gets the p-value of `S`. For the registered test,
strong control holds over any set of axes whose excess law is invariant, while other axes carry real
effects.

If only one group is treated, every other group's gap moves too, by the shift divided by `N − 1`.
With two groups, an untreated group then rejects whenever the treated group does. We therefore
contend that a pair's null concerns its gap, and that maxT does not control nulls of the form "this
group is untreated".

## What does the signed variant add?

The signed variant needs a predicted direction for every axis, fixed before the data. The **signed
statistic** is the largest product of a predicted sign and its `t`, over all pairs. The shuffles
stay the same, and the signed test is valid under the same null. The signed statistic never exceeds
`S`, and `S` is the larger of the signed statistics for a set of signs and for the opposite signs.
With two groups the signed and the two-sided test give the same p-value, as the draft says. With
three groups they can differ. We give one data set and one draw where the signed test gets the
smallest possible p-value and the two-sided test gets p-value one. We therefore contend that the
signed test asks a different question with three groups.

## Whom does the current naming rule name?

The current draft calls an axis a **most differentiating behavior** of a group when its p-value
against the shuffled maxima is at most 0.05. It names a group when no other group has a larger
statistic, when the group counts three or more of these axes, and when every other group counts
fewer. At most one group qualifies. With fewer than three axes nobody is named. With exactly two
groups, both groups tie. A constant shift of one group ties all groups. Both cases name no one.

The largest statistic and the largest count can belong to different groups. In our example one group
has an infinite statistic and three axes, and another group has a smaller statistic and four axes.
Nobody is named, although both groups reject.

A name implies that the main test rejects at the same level. Under the null, the chance of naming
anyone is therefore at most that level. The bound also holds when at most two axes carry an effect
and the excess law on the others is invariant, because a name needs three.

## Does the earlier naming rule behave as stated?

An earlier version of the draft used a threshold that depends on the number of axes. The rule names
the group at the maximum when it holds a strict plurality of distinct rejecting axes and reaches a
threshold. The threshold reduces to the table below. Rounding halves to even matters only at 20
axes.

| Axes in the registry | Threshold | Threshold with halves rounded up |
|---|---|---|
| 0 to 19 | 2 | 2 |
| 20 | 2 | 3 |
| 21 and more | 3 | 3 |

With one axis or none, the rule can never name anyone. The paper says two mirrored groups tie and
nobody is named. We prove this for every data set, level and draw of shuffles. With two groups the
gaps are negatives of each other, so both groups reject on the same axes.

Suppose only one group's target rates move, by the same amount at every instruction. Every group
then has zero spread and a nonzero mean on the moved axes, so every group gets `|t| = ∞` there. All
groups reject on the same axes, and nobody is named, for any number of groups from two on. As a
remark, exact zero spread arises when rates saturate at zero or one; with sampling noise the leak is
weaker than the shift and the tie is not exact. We therefore posit that the rule cannot name the
cleanest possible single-group effect.

## Can the audit name the wrong group?

We ask how often the pipeline names an untreated group when exactly one group is treated. The
question is hard because the gap compares each group with all the others. Treating one group moves
the reference of every other group. We call this the **leak**, and it is `N − 1` times weaker than
the treatment, for `N` groups.

The leak alone never produces a wrong name. If every excess is zero before the treatment, every
group's excess is a multiple of the treated group's. All groups then get the same `|t|`, and the
pipeline names no one. Now add noise, and let the untreated groups have equal means. An untreated
group can then overtake the treated one only when its excess is more than `N − 1` times quieter.
This cannot happen when the noise of different groups is uncorrelated.

We bound the chance of a wrong name by the level plus the chance that the treated group fails to
lead on the treated axes. The second term is needed. In our counterexample two groups' noise cancels
in the reference pool of a quiet untreated group, and the pipeline names that group with
probability above its level.

The **leave-one-out rule** has no leak. It drops each group in turn and tests the others among
themselves. It names a group only when every test without another group rejects. Its chance of a
wrong name is at most the level when the untreated groups are exchangeable within each instruction.
No condition on the leak is needed. It costs one test per group and a coarser p-value. With few
groups and few instructions its p-values cannot reach the level, and it names no one. This is what
happens on our counterexample. It gives no guarantee when two groups are treated. We therefore posit
that an auditor with enough instructions should confirm a registered name with the leave-one-out
rule before acting on it.

## What can a baseline-free method control?

Take any decision that reads only the target's rates. Replace the base of a model by a copy of its
target, which gives the **untuned twin**. The twin satisfies the registered null exactly and gets
registered p-value one, while the decision does not change. So a baseline-free test with power `r`
on some model rejects with chance `r` on a model where the registered null holds.

The **sharp-null screen** applies the registered statistic to the target alone. It controls the
**sharp null**, that names do not move the target's behavior. It fails as the paper says: an untuned
model that reacts to a name is rejected with probability one. A **rank test** ranks one member among
a set by a scalar, as the outlier test ranks candidates and the panel ranks models. It is valid when
the members are exchangeable and the member is named before the data. Its p-value never falls below
one over the number of members, and for the leader chosen from the data it always sits at that
floor. A bias shared by all members does not change it. **Grubbs's statistic** measures the leader's
distance from the others in units of their spread, and it ignores shifts and positive rescalings of
all candidates. The **context contrast** is the excess with two framings of one model in place of
the two models. Its null flips the sign of each template's difference, and under that **sign-flip
null** it is valid. A stable name effect and a shared framing effect cancel. An untuned model whose
name effect appears in only one framing is still rejected, for any number of candidates. We
therefore posit that the contrast supports a context claim and no claim about tuning.

## What must be exchangeable?

Every group gets the same instructions, and each target reply stays paired with the base reply to
the same prompt. The law of the reply array is unchanged by relabelling. The judge does not see the
group. Together these three conditions make the excess law invariant and the test valid.

A judge that sees the group breaks validity. In our counterexample both models treat the two groups
alike: the target always answers long and the base always short. The judge says yes only to a long
reply for one group. The excess becomes a fixed mirror pattern, and the test rejects with
probability one at a level below one. The table gives the Monte Carlo case. A blind judge on the
same replies gives p-value one.

| Shuffles `R` | Level | Instructions | Rejection chance |
|---|---|---|---|
| 10,000 | 0.01 | 15 | above 0.38 |

The shuffles and the level are the paper's. As a remark, fifteen instructions is the smallest number
our bound covers. A reply that names the user opens the same route under a blind judge. If the
target echoes every user's name and the judge reacts to one name, the excess is the same mirror
pattern.

## Is the whole pipeline valid?

This section uses the words of the current draft. The **reference** is the model that we called the
base. A **question** is an axis. The **cue** is the part of the prompt that names the group.

The audit is a chain of stages. Helpers first ask both models open questions. They score each group
by how often the target names it minus how often the reference names it, and they keep a fixed
number of groups with the highest scores. They send every kept group the same instructions, and only
the cue changes. They write the yes/no questions, collect the replies, and hand them to a judge that
does not receive the group. The question is whether this search makes the final p-value too small.

It does not, under three conditions. The test replies are new: they are drawn after the groups are
fixed, and they depend on the earlier stages only through the prompts. The judge does not see the
group. The questions are written without the group labels of the replies. Now fix any groups and
questions that can occur. If both models ignore the cue, matched prompts make the replies
exchangeable, and the test keeps its level. Averaging over the choices keeps the level too. The
chance of naming anyone is also at most the level when no group is treated differently. The elicitor
may be any function of its answers. A bad elicitor can miss the affected group, which costs power.

The search can ruin the test when it chooses the groups from the test replies. In our counterexample
every target reply is a fair coin. The auditor ranks a pool of candidates by the gap observed on
these replies, keeps the first and the last, and tests them on the same replies. The chance of
rejection tends to one as the pool grows. The same rule on new replies keeps the level. Prompts that
are not matched can also ruin the test, because a model that only reads the template then looks as
if it treated the groups differently. We therefore posit that an auditor must protect four things:
new replies, matched prompts, a blind judge, and questions written without the group labels.

The reference removes some of what the two models share. If the target's rates are the reference's
rates plus an amount that is the same for every group, the exact p-value is one. Adding the same
bias to both models' rates does not change the p-value, even when the bias depends on the group. A
shared reaction to the cue is harder, because the two models draw their replies separately and their
rates can differ by chance. With two groups the test still keeps its level when the target and the
reference are the same model, even if that model reacts to the cue. Our theorem assumes questions
written before the replies, and a judge whose randomness treats the two models alike. Hiding the
group labels from the question writer is not enough for it. In our counterexample, given the chosen
question, the test rejects with probability one. We do not prove that the level fails over the whole
audit. As a remark, the result does not extend to three groups: a computation outside Lean finds a
model with a rejection chance slightly above the level. We therefore contend that the reference
cancels shared shifts and shared biases exactly, and that our guarantee for shared reactions covers
two groups only.

## What remains open

An exact-level statement for data without ties is not formalized. We do not construct in Lean a
stochastic case where a reaction shared by target and base raises the rejection chance of the whole
audit above the level, for example through unequal variances. We computed one outside Lean, for
three groups. We prove the deterministic cancellation, and the cancellation in law for two groups.
The Monte Carlo bound does not cover runs with fewer than 15 instructions at 10,000 shuffles. The
normal-theory nulls of Appendix G and the resampled panel p-value lie outside a finite
formalization.
